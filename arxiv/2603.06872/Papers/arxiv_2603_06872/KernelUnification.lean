module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_06872.KoopmanSemiflow
public import Papers.arxiv_2603_06872.MercerProjection
public import Papers.arxiv_2603_06872.ReproducingKernel

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Green's Function Symmetrization, Laplace Resolvent, and Kernel Unification

Formalization under standard Lean axioms of the Green's function symmetrization kernel, Laplace
resolvent kernel, Green-versus-characteristics equivalence, and kernel-unification theorem from
Sections 3.1, 3.3, and Appendices C–D of `arXiv:2603.06872v1`.

## Main declarations
* `greenSymmKernel`, `weightedGreenKernel`, `weightedGreenKernel_eq_integral`,
  `greenSymmKernel_symm`, `posSemidef_greenSymmKernel`, `continuous_greenSymmKernel`,
  `greenSymmContinuousKernel`, `integral_quadForm_greenSymmContinuousKernel_nonneg`,
  `greenSymmKernel_rkhs_embeddings`, `not_exists_l2_green_section_planar_transport`.
* `resolvent_along_flow`, `resolvent_along_globalFlow`, `resolvent_distributional_pairing`,
  `resolvent_measurePreserving_spatial_change`, `resolvent_along_flow_shifted`,
  `integrableOn_koopmanL2Resolvent`, `norm_koopmanL2Resolvent_le`,
  `resolvent_counterexample_nonpos_alpha`.
* `greenFunctionSolution_normalized`, `greenFunctionSolution_weighted_recovery`,
  `greenCharacteristicsEquivalence`, `greenFunctionSolution_unnormalized_counterexample`.
* `greenSolutionMap`, `kernel_operatorEnergy_eq_greenSymmKernel`,
  `kernel_operatorEnergy_isometry_eq_greenSymmKernel`, `constSpeedResolventKernel`,
  `constSpeedGreenSection`, `integral_constSpeedGreenSection_mul`,
  `constSpeedGreenSymm_eq_symmetrizedResolvent`, `kernelUnification_literal_counterexample`.

## Source correspondence
* `main_koopman.tex` (`arXiv:2603.06872v1`): Section 3.1 (lines
  458–517; `\label{lem:resolvent}`, lines 520–577), Section 3.3 (`\label{thm:unification}`, lines
  752–772), Appendix C (`\label{sect:C}`, lines 2308–2367), and Appendix D
  (`\label{sect:proof_thm_unification}`, lines 2375–2470).

## Formalization Notes
* Section 3.1 (`arXiv:2603.06872v1`, lines 489–507): in `d ≥ 2`, raw transport Green sections carry
  a transverse Dirac factor (`not_exists_l2_green_section_planar_transport`).
* `\label{lem:resolvent}` (`arXiv:2603.06872v1`, lines 520–532): unshifted `e^{-α t}` requires
  `0 < α` (`resolvent_counterexample_nonpos_alpha`), whereas `e^{-(α - λ) t}` converges for
  `lam.re < α` (`resolvent_along_flow_shifted`).
* `\label{thm:GreenFunctionSolution}` (`arXiv:2603.06872v1`, lines 2308–2336): exact recovery uses
  `g = (2 * λ) • φ` (`greenFunctionSolution_normalized`,
  `greenFunctionSolution_unnormalized_counterexample`).
* `\label{thm:unification}` & `\label{sect:proof_thm_unification}` (`arXiv:2603.06872v1`, lines
  752–772, 2378–2469): `K^{var} = K^G` holds on `‖L u‖²`, while `K^{res}_α` depends on `α` and is
  asymmetric, matching `K^G` off-diagonal at `α = λ` after symmetrizing
  (`constSpeedGreenSymm_eq_symmetrizedResolvent`, `kernelUnification_literal_counterexample`).
-/

public section
noncomputable section
namespace Papers.arxiv_2603_06872

open Filter Function MeasureTheory Metric RKHS Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal

/-! ### 1. Green's Function Symmetrization Kernel and Planar Transverse Obstruction -/

section GreenSymmetrization
variable {X H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]

/-- Abstract Green's function symmetrization kernel `K^G(x, y) = ⟪g x, g y⟫_ℝ` for `g : X → H₀`. -/
def greenSymmKernel (g : X → H₀) (x y : X) : ℝ := ⟪g x, g y⟫_ℝ
/-- Unfolding formula for `greenSymmKernel`. -/
theorem greenSymmKernel_def (g : X → H₀) (x y : X) : greenSymmKernel g x y = ⟪g x, g y⟫_ℝ := by rfl
@[simp, grind =]
theorem greenSymmKernel_apply (g : X → H₀) (x y : X) :
    greenSymmKernel g x y = ⟪g x, g y⟫_ℝ := by rfl
/-- Symmetry of `greenSymmKernel`: `greenSymmKernel g x y = greenSymmKernel g y x`. -/
theorem greenSymmKernel_symm (g : X → H₀) (x y : X) :
    greenSymmKernel g x y = greenSymmKernel g y x := real_inner_comm (g y) (g x)
/-- Positive semidefiniteness of `greenSymmKernel g` for any Hilbert section `g : X → H₀`. -/
theorem posSemidef_greenSymmKernel (g : X → H₀) : Matrix.PosSemidef (greenSymmKernel g) := by
  refine posSemidef_of_symm_of_fin_sum (greenSymmKernel_symm g) fun q x α ↦ ?_
  have hnorm : (∑ i : Fin q, ∑ j : Fin q, α i * α j * greenSymmKernel g (x i) (x j)) =
      ‖∑ i : Fin q, α i • g (x i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, greenSymmKernel_apply]; ring
  rw [hnorm]; exact sq_nonneg _
/-- Joint continuity of `greenSymmKernel g` on `X × X` when `g : X → H₀` is continuous. -/
theorem continuous_greenSymmKernel [TopologicalSpace X] {g : X → H₀} (hg : Continuous g) :
    Continuous (Function.uncurry (greenSymmKernel g)) :=
  (hg.comp continuous_fst).inner (hg.comp continuous_snd)
/-- Continuous bundled Green's function symmetrization kernel `C(X × X, ℝ)` when `Continuous g`. -/
def greenSymmContinuousKernel [TopologicalSpace X] {g : X → H₀} (hg : Continuous g) :
    C(X × X, ℝ) := ⟨Function.uncurry (greenSymmKernel g), continuous_greenSymmKernel hg⟩
/-- Unfolding formula for `greenSymmContinuousKernel`. -/
theorem greenSymmContinuousKernel_def [TopologicalSpace X] {g : X → H₀} (hg : Continuous g) :
    greenSymmContinuousKernel hg =
      ⟨Function.uncurry (greenSymmKernel g), continuous_greenSymmKernel hg⟩ := by rfl
@[simp, grind =]
theorem greenSymmContinuousKernel_apply [TopologicalSpace X] {g : X → H₀} (hg : Continuous g)
    (p : X × X) : greenSymmContinuousKernel hg p = ⟪g p.1, g p.2⟫_ℝ := by rfl
/-- Positive semidefiniteness of `fun x y ↦ greenSymmContinuousKernel hg (x, y)`. -/
theorem posSemidef_greenSymmContinuousKernel [TopologicalSpace X] {g : X → H₀} (hg : Continuous g) :
    Matrix.PosSemidef fun x y : X ↦ greenSymmContinuousKernel hg (x, y) :=
  posSemidef_greenSymmKernel g
end GreenSymmetrization

section WeightedGreenKernel
variable {X Ω : Type*} [MeasurableSpace Ω]
/-- Weighted `L²` Green's function symmetrization kernel on `Lp ℝ 2 (μ.withDensity w)`. -/
def weightedGreenKernel (μ : Measure Ω) (w : Ω → ℝ≥0∞)
    (g : X → Lp ℝ 2 (μ.withDensity w)) (x y : X) : ℝ := greenSymmKernel g x y
/-- Unfolding formula for `weightedGreenKernel`. -/
theorem weightedGreenKernel_def (μ : Measure Ω) (w : Ω → ℝ≥0∞)
    (g : X → Lp ℝ 2 (μ.withDensity w)) (x y : X) :
    weightedGreenKernel μ w g x y = greenSymmKernel g x y := by rfl
@[simp, grind =]
theorem weightedGreenKernel_apply (μ : Measure Ω) (w : Ω → ℝ≥0∞)
    (g : X → Lp ℝ 2 (μ.withDensity w)) (x y : X) :
    weightedGreenKernel μ w g x y = ⟪g x, g y⟫_ℝ := by rfl
/-- Integral formula `weightedGreenKernel μ w g x y = ∫ ξ, g x ξ * g y ξ ∂(μ.withDensity w)`. -/
theorem weightedGreenKernel_eq_integral (μ : Measure Ω) (w : Ω → ℝ≥0∞)
    (g : X → Lp ℝ 2 (μ.withDensity w)) (x y : X) :
    weightedGreenKernel μ w g x y = ∫ ξ, g x ξ * g y ξ ∂(μ.withDensity w) := by
  rw [weightedGreenKernel_apply, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]
end WeightedGreenKernel

section CompactGreenRKHS
variable {X H₀ : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
/-- Nonnegativity of `∫ x, ∫ y, u x * greenSymmContinuousKernel hg (x, y) * u y ∂μ ∂μ` for any
`u : Lp ℝ 2 μ` on a compact metric space `X` with finite Borel measure `μ`. -/
theorem integral_quadForm_greenSymmContinuousKernel_nonneg (μ : Measure X) [IsFiniteMeasure μ]
    {g : X → H₀} (hg : Continuous g) (u : Lp ℝ 2 μ) :
    0 ≤ ∫ x, ∫ y, u x * greenSymmContinuousKernel hg (x, y) * u y ∂μ ∂μ := by
  let K : C(X × X, ℝ) := greenSymmContinuousKernel hg
  have hK : Matrix.PosSemidef fun x y : X ↦ K (x, y) := posSemidef_greenSymmContinuousKernel hg
  let T := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
  have hpos_inner : 0 ≤ ⟪u, T u⟫_ℝ := by
    have hTu : T u = rkhsToLp μ hK ((rkhsToLp μ hK).adjoint u) := by
      rw [← ContinuousLinearMap.comp_apply, rkhsToLp_comp_adjoint μ hK]
    rw [hTu, ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hae_T := (hilbertSchmidtIntegralCLM_eq_iff.mp (rfl : T u = T u)).symm
  have hae_K := Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))
  have heq : ⟪u, T u⟫_ℝ = ∫ x, ∫ y, u x * K (x, y) * u y ∂μ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hae_T, hae_K] with x hxT hxK
    rw [RCLike.inner_apply, conj_trivial, mul_comm (T u x) (u x), hxT]
    have hK_int : (∫ y, (K.toLp 2 (μ.prod μ) ℝ) (x, y) * u y ∂μ) = ∫ y, K (x, y) * u y ∂μ := by
      refine integral_congr_ae ?_; filter_upwards [hxK] with y hy; rw [hy]
    rw [hK_int, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  exact heq ▸ hpos_inner
/-- Symmetry, joint continuity, Moore–Aronszajn reproducing identity, and continuous injective RKHS
embeddings of `greenSymmKernel g` into `C(X, ℝ)` and `Lp ℝ 2 ν` on compact `X`. -/
theorem greenSymmKernel_rkhs_embeddings (ν : Measure X) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    {g : X → H₀} (hg : Continuous g) :
    (∀ x y : X, greenSymmKernel g x y = greenSymmKernel g y x) ∧
    Continuous (Function.uncurry (greenSymmKernel g)) ∧
    (∀ x y : X, kernel (Matrix.PosSemidef.KolmogorovSpace (posSemidef_greenSymmKernel g)) x y 1 =
      greenSymmKernel g x y) ∧
    Function.Injective (kolmogorovToContinuousMap (posSemidef_greenSymmContinuousKernel hg)) ∧
    Function.Injective (rkhsToLp ν (posSemidef_greenSymmContinuousKernel hg)) :=
  ⟨greenSymmKernel_symm g, continuous_greenSymmKernel hg,
    thm1_forward (posSemidef_greenSymmKernel g),
    kolmogorovToContinuousMap_injective (posSemidef_greenSymmContinuousKernel hg),
    rkhsToLp_injective ν (posSemidef_greenSymmContinuousKernel hg)⟩
end CompactGreenRKHS

section PlanarTransverseObstruction
private lemma hasCompactSupport_prod_mul (a b : ℝ → ℝ) {R : ℝ}
    (ha : ∀ x, R ≤ |x| → a x = 0) (hb : ∀ y, R ≤ |y| → b y = 0) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ a p.1 * b p.2) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R) ?_
  intro p hp; rw [Function.mem_support] at hp
  have h1 : |p.1| < R := by by_contra h; exact hp (by rw [ha p.1 (not_lt.mp h), zero_mul])
  have h2 : |p.2| < R := by by_contra h; exact hp (by rw [hb p.2 (not_lt.mp h), mul_zero])
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (le_of_lt h1) (le_of_lt h2)

private def planarBump0 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
private def planarBump1 : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
private def planarPsiBase (p : ℝ × ℝ) : ℝ := planarBump0 p.1 * planarBump1 p.2
private def planarPsiSeq (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  planarBump0 p.1 * planarBump0 ((n + 1 : ℝ) * p.2)

private lemma planarBump_dom (n : ℕ) (y : ℝ) :
    planarBump0 ((n + 1 : ℝ) * y) ≤ planarBump1 y := by
  by_cases hy : |y| ≤ 2
  · have hmem : y ∈ closedBall (0 : ℝ) planarBump1.rIn := by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hy
    rw [planarBump1.one_of_mem_closedBall hmem]; exact planarBump0.le_one
  · push Not at hy
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have h2 : planarBump0.rOut ≤ dist ((n + 1 : ℝ) * y) 0 := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_one.trans hn1)]
      exact (le_of_lt hy).trans (le_mul_of_one_le_left (abs_nonneg y) hn1)
    rw [planarBump0.zero_of_le_dist h2]; exact planarBump1.nonneg
private lemma ae_planar_snd_ne_zero : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 0 := by
  rw [ae_iff]
  have hset : {p : ℝ × ℝ | ¬ p.2 ≠ 0} = (univ : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ) := by
    ext ⟨x, y⟩; simp
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
private lemma hasCompactSupport_planarPsiBase : HasCompactSupport planarPsiBase :=
  hasCompactSupport_prod_mul planarBump0 planarBump1 (R := 3)
    (fun x hx ↦ planarBump0.zero_of_le_dist (by
      have hr0 : planarBump0.rOut = 2 := rfl
      rw [dist_zero_right, Real.norm_eq_abs, hr0]; linarith))
    (fun y hy ↦ planarBump1.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact hy))
private lemma hasCompactSupport_planarPsiSeq (n : ℕ) : HasCompactSupport (planarPsiSeq n) :=
  hasCompactSupport_prod_mul planarBump0 (fun y ↦ planarBump0 ((n + 1 : ℝ) * y)) (R := 2)
    (fun x hx ↦ planarBump0.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact hx))
    (fun y hy ↦ planarBump0.zero_of_le_dist (by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_one.trans hn1)]
      exact hy.trans (le_mul_of_one_le_left (abs_nonneg y) hn1)))

/-- **Planar `d = 2` transverse obstruction for raw Green sections**: for constant planar transport
`L u(x₀, x₁) = ∂_{x₀} u` on `ℝ × ℝ`, there is no measurable `G : ℝ × ℝ → ℝ` such that
`p ↦ G p * (-deriv (fun s ↦ ψ (s, p.2)) p.1)` is integrable and reproduces `ψ (0, 0)` for all
smooth compactly supported `ψ : ℝ × ℝ → ℝ`. -/
theorem not_exists_l2_green_section_planar_transport :
    ¬ ∃ G : ℝ × ℝ → ℝ, Measurable G ∧
      ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Integrable (fun p : ℝ × ℝ ↦ G p * (-deriv (fun s : ℝ ↦ ψ (s, p.2)) p.1)) ∧
          (∫ p : ℝ × ℝ, G p * (-deriv (fun s : ℝ ↦ ψ (s, p.2)) p.1)) = ψ (0, 0) := by
  rintro ⟨G, hGm, hG⟩
  have h0_c1 : ContDiff ℝ 1 planarBump0 := planarBump0.contDiff
  have h0_diff (s : ℝ) : DifferentiableAt ℝ planarBump0 s := (h0_c1.differentiable one_ne_zero) s
  have hr0 : planarBump0.rOut = 2 := rfl
  have hd_base (p : ℝ × ℝ) :
      deriv (fun s : ℝ ↦ planarPsiBase (s, p.2)) p.1 = deriv planarBump0 p.1 * planarBump1 p.2 :=
    deriv_mul_const (h0_diff p.1) (planarBump1 p.2)
  have hd_seq (n : ℕ) (p : ℝ × ℝ) :
      deriv (fun s : ℝ ↦ planarPsiSeq n (s, p.2)) p.1 =
        deriv planarBump0 p.1 * planarBump0 ((n + 1 : ℝ) * p.2) :=
    deriv_mul_const (h0_diff p.1) (planarBump0 ((n + 1 : ℝ) * p.2))
  have hBase_sm : ContDiff ℝ (⊤ : ℕ∞) planarPsiBase :=
    ((planarBump0.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst).mul
      ((planarBump1.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd)
  have hSeq_sm (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (planarPsiSeq n) :=
    ((planarBump0.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst).mul
      ((planarBump0.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.mul contDiff_snd))
  have hF_meas (n : ℕ) : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ G p * (-deriv (fun s : ℝ ↦ planarPsiSeq n (s, p.2)) p.1)) volume := by
    have heq : (fun p : ℝ × ℝ ↦ G p * (-deriv (fun s : ℝ ↦ planarPsiSeq n (s, p.2)) p.1)) =
        fun p : ℝ × ℝ ↦ G p * -(deriv planarBump0 p.1 * planarBump0 ((n + 1 : ℝ) * p.2)) := by
      ext p; rw [hd_seq]
    rw [heq]
    exact (hGm.mul (continuous_neg.comp (((h0_c1.continuous_deriv le_rfl).comp continuous_fst).mul
      (planarBump0.continuous.comp (continuous_const.mul continuous_snd)))).measurable
      ).aestronglyMeasurable
  have hF_le (n : ℕ) : ∀ᵐ p : ℝ × ℝ ∂volume,
      ‖G p * (-deriv (fun s : ℝ ↦ planarPsiSeq n (s, p.2)) p.1)‖ ≤
        ‖G p * (-deriv (fun s : ℝ ↦ planarPsiBase (s, p.2)) p.1)‖ :=
    Eventually.of_forall fun p ↦ by
      rw [hd_seq, hd_base, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_neg,
        abs_mul, abs_mul, abs_of_nonneg (planarBump0.nonneg' _),
        abs_of_nonneg (planarBump1.nonneg' _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (planarBump_dom n p.2) (abs_nonneg _)) (abs_nonneg _)
  have hF_lim : ∀ᵐ p : ℝ × ℝ ∂volume, Tendsto
      (fun n ↦ G p * (-deriv (fun s : ℝ ↦ planarPsiSeq n (s, p.2)) p.1)) atTop (𝓝 0) := by
    filter_upwards [ae_planar_snd_ne_zero] with p hp2
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / |p.2|)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hpos : 0 < |p.2| := abs_pos.mpr hp2
    have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hn
    have hdist : planarBump0.rOut ≤ dist ((n + 1 : ℝ) * p.2) 0 := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (le_add_of_nonneg_of_le (Nat.cast_nonneg n) zero_le_one), hr0]
      exact ((div_lt_iff₀ hpos).mp hN).le.trans (mul_le_mul_of_nonneg_right hle hpos.le)
    rw [hd_seq, planarBump0.zero_of_le_dist hdist, mul_zero, neg_zero, mul_zero]
  have htend := tendsto_integral_of_dominated_convergence
    (fun p ↦ ‖G p * (-deriv (fun s : ℝ ↦ planarPsiBase (s, p.2)) p.1)‖) hF_meas
    (hG planarPsiBase hBase_sm hasCompactSupport_planarPsiBase).1.norm hF_le hF_lim
  have hval (n : ℕ) :
      (∫ p : ℝ × ℝ, G p * (-deriv (fun s : ℝ ↦ planarPsiSeq n (s, p.2)) p.1)) = 1 := by
    rw [(hG (planarPsiSeq n) (hSeq_sm n) (hasCompactSupport_planarPsiSeq n)).2]
    dsimp only [planarPsiSeq]
    rw [mul_zero, planarBump0.one_of_mem_closedBall (mem_closedBall_self zero_le_one), mul_one]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
    (by simpa only [integral_zero] using htend.congr hval))
end PlanarTransverseObstruction

/-! ### 2. Distributional and Operator Laplace Resolvent -/
section LaplaceResolvent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma laplace_resolvent_curve_complex {μc : ℂ} (hμc : 0 < μc.re) {h h' : ℝ → ℂ}
    (hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t) (hh'_cont : Continuous h')
    (hh_bdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖h t‖ ≤ M)
    (hh'_bdd : ∃ M' : ℝ, ∀ t : ℝ, 0 ≤ t → ‖h' t‖ ≤ M') :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-μc * t) * (μc * h t - h' t) = h 0 := by
  obtain ⟨M, hM⟩ := hh_bdd; obtain ⟨M', hM'⟩ := hh'_bdd
  let g : ℝ → ℂ := fun t ↦ -Complex.exp (-μc * t) * h t
  let g' : ℝ → ℂ := fun t ↦ Complex.exp (-μc * t) * (μc * h t - h' t)
  have hexp (t : ℝ) :
      HasDerivAt (fun r : ℝ ↦ -Complex.exp (-μc * r)) (μc * Complex.exp (-μc * t)) t := by
    have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-μc * z)) (Complex.exp (-μc * t) * (-μc))
        (t : ℂ) := by
      convert! (Complex.hasDerivAt_exp (-μc * (t : ℂ))).comp (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).const_mul (-μc)) using 1; simp
    convert! h1.comp_ofReal.neg using 1; ring
  have hg_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := fun t _ ↦ by
    convert! (hexp t).mul (hh_deriv t) using 1; dsimp only [g']; ring
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh_deriv t).continuousAt
  have hexp_norm (t : ℝ) : ‖Complex.exp (-μc * (t : ℂ))‖ = Real.exp (-μc.re * t) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hg'_int : IntegrableOn g' (Ioi (0 : ℝ)) := by
    have hmeas : AEStronglyMeasurable g' (volume.restrict (Ioi (0 : ℝ))) :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        ((continuous_const.mul hh_cont).sub hh'_cont)).aestronglyMeasurable
    refine ((exp_neg_integrableOn_Ioi (0 : ℝ) hμc).const_mul (‖μc‖ * max M 0 + max M' 0)).mono'
      hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1 : ‖h t‖ ≤ max M 0 := (hM t (le_of_lt ht)).trans (le_max_left M 0)
    have h2 : ‖h' t‖ ≤ max M' 0 := (hM' t (le_of_lt ht)).trans (le_max_left M' 0)
    dsimp only [g']; rw [norm_mul, hexp_norm, mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (norm_sub_le (μc * h t) (h' t)).trans
      (by rw [norm_mul]; exact add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2)
  have htend : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμc))).const_mul (max M 0)))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [g]; rw [norm_mul, norm_neg, hexp_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left M 0)) (Real.exp_pos _).le
  simpa only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_one_mul, zero_sub,
    neg_neg] using integral_Ioi_of_hasDerivAt_of_tendsto' hg_deriv hg'_int htend
private lemma laplace_resolvent_curve_real {α : ℝ} (hα : 0 < α) {h h' : ℝ → ℝ}
    (hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t) (hh'_cont : Continuous h')
    (hh_bdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |h t| ≤ M)
    (hh'_bdd : ∃ M' : ℝ, ∀ t : ℝ, 0 ≤ t → |h' t| ≤ M') :
    ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * (α * h t - h' t) = h 0 := by
  obtain ⟨M, hM⟩ := hh_bdd; obtain ⟨M', hM'⟩ := hh'_bdd
  have hC := laplace_resolvent_curve_complex (μc := (α : ℂ)) (by simp [hα])
    (h := fun t ↦ (h t : ℂ)) (h' := fun t ↦ (h' t : ℂ))
    (fun t ↦ (hh_deriv t).ofReal_comp) (Complex.continuous_ofReal.comp hh'_cont)
    ⟨M, fun t ht ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM t ht⟩
    ⟨M', fun t ht ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM' t ht⟩
  have heq : (fun t : ℝ ↦ Complex.exp (-(α : ℂ) * t) * ((α : ℂ) * (h t : ℂ) - (h' t : ℂ))) =
      fun t : ℝ ↦ ((Real.exp (-α * t) * (α * h t - h' t) : ℝ) : ℂ) := by
    ext t; rw [show Complex.exp (-(α : ℂ) * (t : ℂ)) = ((Real.exp (-α * t) : ℝ) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring]; push_cast; ring
  rw [heq] at hC; exact Complex.ofReal_injective ((integral_ofReal (𝕜 := ℂ)).symm.trans hC)
/-- **Pointwise trajectory Laplace resolvent identity**: for `0 < α`, a trajectory `t ↦ s t x`
solving `s 0 x = x` and `HasDerivAt (fun r ↦ s r x) (f (s t x)) t`, and bounded `ψ : E → ℝ` with
continuous bounded orbit derivative,
`∫ t in Ioi 0, Real.exp (-α * t) * (α * ψ (s t x) - fderiv ℝ ψ (s t x) (f (s t x))) = ψ x`. -/
theorem resolvent_along_flow {α : ℝ} (hα : 0 < α) {s : ℝ → E → E} {f : E → E} {ψ : E → ℝ} {x : E}
    (hs0 : s 0 x = x) (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r x) (f (s t x)) t)
    (hψ_diff : ∀ t : ℝ, DifferentiableAt ℝ ψ (s t x))
    (hψ_cont_deriv : Continuous (fun t : ℝ ↦ fderiv ℝ ψ (s t x) (f (s t x))))
    (hψ_bdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |ψ (s t x)| ≤ M)
    (hψ_deriv_bdd : ∃ M' : ℝ, ∀ t : ℝ, 0 ≤ t → |fderiv ℝ ψ (s t x) (f (s t x))| ≤ M') :
    ∫ t in Ioi (0 : ℝ),
      Real.exp (-α * t) * (α * ψ (s t x) - fderiv ℝ ψ (s t x) (f (s t x))) = ψ x := by
  simpa only [hs0] using laplace_resolvent_curve_real hα (h := fun t ↦ ψ (s t x))
    (h' := fun t ↦ fderiv ℝ ψ (s t x) (f (s t x)))
    (fun t ↦ (hψ_diff t).hasFDerivAt.comp_hasDerivAt t (hs_ode t)) hψ_cont_deriv hψ_bdd
    hψ_deriv_bdd
/-- Specialization of `resolvent_along_flow` to `globalFlow f hf` on a complete space `E`. -/
theorem resolvent_along_globalFlow [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → E} {K : ℝ≥0}
    (hf : LipschitzWith K f) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_bdd : ∃ M : ℝ, ∀ y : E, |ψ y| ≤ M)
    (hψ_deriv_bdd : ∃ M' : ℝ, ∀ y : E, |fderiv ℝ ψ y (f y)| ≤ M') (x : E) :
    ∫ t in Ioi (0 : ℝ),
      Real.exp (-α * t) * (α * ψ (globalFlow f hf t x) -
        fderiv ℝ ψ (globalFlow f hf t x) (f (globalFlow f hf t x))) = ψ x := by
  obtain ⟨M, hM⟩ := hψ_bdd; obtain ⟨M', hM'⟩ := hψ_deriv_bdd
  have hcont_orb : Continuous (fun t : ℝ ↦
      fderiv ℝ ψ (globalFlow f hf t x) (f (globalFlow f hf t x))) :=
    ((hψ.continuous_fderiv one_ne_zero).comp (continuous_globalFlow_apply f hf x)).clm_apply
      (hf.continuous.comp (continuous_globalFlow_apply f hf x))
  exact resolvent_along_flow hα (globalFlow_zero f hf x) (hasDerivAt_globalFlow f hf x)
    (fun t ↦ (hψ.differentiable one_ne_zero) (globalFlow f hf t x)) hcont_orb
    ⟨M, fun t _ ↦ hM _⟩ ⟨M', fun t _ ↦ hM' _⟩
/-- **Distributional backward-flow Laplace resolvent pairing**: along a two-sided flow `s` solving
`f`, evaluating `(α + f · ∇) ψ` along the backward trajectory `t ↦ s (-t) y` reproduces `ψ y`. -/
theorem resolvent_distributional_pairing {α : ℝ} (hα : 0 < α) {s : ℝ → E → E} {f : E → E}
    {ψ : E → ℝ} {y : E} (hs0 : s 0 y = y)
    (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r y) (f (s t y)) t)
    (hψ_diff : ∀ t : ℝ, DifferentiableAt ℝ ψ (s t y))
    (hψ_cont_deriv : Continuous (fun t : ℝ ↦ fderiv ℝ ψ (s (-t) y) (f (s (-t) y))))
    (hψ_bdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |ψ (s (-t) y)| ≤ M)
    (hψ_deriv_bdd : ∃ M' : ℝ, ∀ t : ℝ, 0 ≤ t → |fderiv ℝ ψ (s (-t) y) (f (s (-t) y))| ≤ M') :
    ∫ t in Ioi (0 : ℝ),
      Real.exp (-α * t) * (α * ψ (s (-t) y) + fderiv ℝ ψ (s (-t) y) (f (s (-t) y))) = ψ y := by
  rcases hψ_deriv_bdd with ⟨M', hM'⟩
  have horb_pos (u : ℝ) : HasDerivAt (fun r ↦ ψ (s r y)) (fderiv ℝ ψ (s u y) (f (s u y))) u :=
    (hψ_diff u).hasFDerivAt.comp_hasDerivAt u (hs_ode u)
  have horb (t : ℝ) :
      HasDerivAt (fun r : ℝ ↦ ψ (s (-r) y)) (-fderiv ℝ ψ (s (-t) y) (f (s (-t) y))) t := by
    simpa only [Function.comp_def, mul_neg, mul_one] using (horb_pos (-t)).comp t (hasDerivAt_neg t)
  simpa only [neg_zero, hs0, sub_neg_eq_add] using laplace_resolvent_curve_real hα
    (h := fun t ↦ ψ (s (-t) y)) (h' := fun t ↦ -fderiv ℝ ψ (s (-t) y) (f (s (-t) y))) horb
    (continuous_neg.comp hψ_cont_deriv) hψ_bdd
    ⟨M', fun t ht ↦ by simpa only [abs_neg] using hM' t ht⟩
/-- Spatial change-of-variables identity on a measure-preserving invertible flow `s`:
`∫ x, k (s t x) * (α * ψ x + fderiv ℝ ψ x (f x)) ∂μ =
  ∫ y, k y * (α * ψ (s (-t) y) + fderiv ℝ ψ (s (-t) y) (f (s (-t) y))) ∂μ`. -/
theorem resolvent_measurePreserving_spatial_change [MeasurableSpace E] {μ : Measure E}
    {s : ℝ → E → E} {f : E → E} (α t : ℝ) (k ψ : E → ℝ)
    (hleft : ∀ x : E, s (-t) (s t x) = x) (hright : ∀ y : E, s t (s (-t) y) = y)
    (hmeas_pos : Measurable (s t)) (hmeas_neg : Measurable (s (-t)))
    (hmp : MeasurePreserving (s t) μ μ) :
    ∫ x, k (s t x) * (α * ψ x + fderiv ℝ ψ x (f x)) ∂μ =
      ∫ y, k y * (α * ψ (s (-t) y) + fderiv ℝ ψ (s (-t) y) (f (s (-t) y))) ∂μ := by
  let e : E ≃ᵐ E := ⟨⟨s t, s (-t), hleft, hright⟩, hmeas_pos, hmeas_neg⟩
  simpa only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_def, hleft] using
    hmp.integral_comp e.measurableEmbedding
      (fun y : E ↦ k y * (α * ψ (s (-t) y) + fderiv ℝ ψ (s (-t) y) (f (s (-t) y))))
/-- **Shifted complex Laplace resolvent identity** for `lam.re < α` along `t ↦ s t x`:
`∫ t in Ioi 0, exp (-((α : ℂ) - lam) * t) * (((α : ℂ) - lam) * ψ (s t x) - f · ∇ψ (s t x)) =
  ψ x`. -/
theorem resolvent_along_flow_shifted {α : ℝ} {lam : ℂ} (hα : lam.re < α) {s : ℝ → E → E}
    {f : E → E} {ψ : E → ℂ} {x : E} (hs0 : s 0 x = x)
    (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r x) (f (s t x)) t)
    (hψ_diff : ∀ t : ℝ, DifferentiableAt ℝ ψ (s t x))
    (hψ_cont_deriv : Continuous (fun t : ℝ ↦ fderiv ℝ ψ (s t x) (f (s t x))))
    (hψ_bdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖ψ (s t x)‖ ≤ M)
    (hψ_deriv_bdd : ∃ M' : ℝ, ∀ t : ℝ, 0 ≤ t → ‖fderiv ℝ ψ (s t x) (f (s t x))‖ ≤ M') :
    ∫ t in Ioi (0 : ℝ),
      Complex.exp (-((α : ℂ) - lam) * t) *
        (((α : ℂ) - lam) * ψ (s t x) - fderiv ℝ ψ (s t x) (f (s t x))) = ψ x := by
  have hμc : 0 < ((α : ℂ) - lam).re := by simp [sub_pos, hα]
  simpa only [hs0] using laplace_resolvent_curve_complex hμc (h := fun t ↦ ψ (s t x))
    (h' := fun t ↦ fderiv ℝ ψ (s t x) (f (s t x)))
    (fun t ↦ (hψ_diff t).hasFDerivAt.comp_hasDerivAt t (hs_ode t)) hψ_cont_deriv hψ_bdd
    hψ_deriv_bdd
/-- **Nonpositive-`α` divergence counterexample for the unshifted Laplace resolvent**: when
`lam = -2`, `α = -1` (`lam.re < α`, `α ≤ 0`), and `f = 0` on `E`, `globalFlow f hf t y = y` is
stationary and `t ↦ Real.exp (-α * t) * ψ (globalFlow f hf t y)` fails to be integrable on `(0, ∞)`
whenever `ψ y ≠ 0`. -/
theorem resolvent_counterexample_nonpos_alpha [CompleteSpace E] {ψ : E → ℝ} {y : E}
    (hψy : ψ y ≠ 0) :
    let lam : ℂ := -2; let α : ℝ := -1; let f : E → E := 0
    let hf : LipschitzWith 0 f := LipschitzWith.const 0
    lam.re < α ∧ α ≤ 0 ∧
      ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * ψ (globalFlow f hf t y)) (Ioi (0 : ℝ)) := by
  intro lam α f hf; refine ⟨by norm_num [lam, α], by norm_num [α], fun hint ↦ ?_⟩
  have hflow_const (t : ℝ) : globalFlow f hf t y = y := by
    have hd (r : ℝ) := hasDerivAt_globalFlow f hf y r
    exact (is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
      (fun r ↦ (hd r).deriv) t 0).trans (globalFlow_zero f hf y)
  let c : ℝ≥0∞ := ENNReal.ofReal |ψ y|
  have hc_ne : c ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hψy)).ne'
  have hle : ∀ t ∈ Ioi (0 : ℝ), c ≤ ‖Real.exp (-α * t) * ψ (globalFlow f hf t y)‖ₑ := fun t ht ↦ by
    rw [hflow_const t, ← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (by dsimp [α]; linarith [mem_Ioi.mp ht])))
  have htop : (⊤ : ℝ≥0∞) ≤ ∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-α * t) * ψ (globalFlow f hf t y)‖ₑ := by
    calc (⊤ : ℝ≥0∞) = c * volume (Ioi (0 : ℝ)) := by rw [Real.volume_Ioi, ENNReal.mul_top hc_ne]
      _ = ∫⁻ _ in Ioi (0 : ℝ), c := (setLIntegral_const (Ioi (0 : ℝ)) c).symm
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-α * t) * ψ (globalFlow f hf t y)‖ₑ :=
            setLIntegral_mono' measurableSet_Ioi hle
  exact not_lt_of_ge htop hint.2
end LaplaceResolvent

section KoopmanL2Resolvent
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
private lemma integral_exp_neg_shift_Ioi {r : ℝ} (hr : 0 < r) (m : ℝ) :
    ∫ ξ in Ioi m, Real.exp (-r * (ξ - m)) = r⁻¹ := by
  let f : ℝ → ℝ := fun ξ ↦ -r⁻¹ * Real.exp (-r * (ξ - m))
  have hderiv : ∀ ξ ∈ Ici m, HasDerivAt f (Real.exp (-r * (ξ - m))) ξ := fun ξ _ ↦ by
    convert! ((((hasDerivAt_id' ξ).sub_const m).const_mul (-r)).exp).const_mul (-r⁻¹) using 1
    field_simp [hr.ne']
  have hint : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-r * (ξ - m))) (Ioi m) := by
    have heq : (fun ξ : ℝ ↦ Real.exp (-r * (ξ - m))) =
        fun ξ : ℝ ↦ Real.exp (r * m) * Real.exp (-r * ξ) := by
      ext ξ; rw [← Real.exp_add]; congr 1; ring
    rw [heq]; exact (exp_neg_integrableOn_Ioi m hr).const_mul _
  have htend : Tendsto f atTop (𝓝 0) := by
    have h0 := (Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right atTop (-m)
      tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.mpr hr))).const_mul (-r⁻¹)
    rwa [mul_zero] at h0
  simpa only [f, sub_self, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] using
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
/-- Bochner integrability of the `L²` Koopman resolvent integrand on `(0, ∞)` for `0 < α`. -/
theorem integrableOn_koopmanL2Resolvent {α : ℝ} (hα : 0 < α) {s : ℝ → Ω → Ω}
    (hs : ∀ t : ℝ, MeasurePreserving (s t) μ μ) (u : Lp ℝ 2 μ)
    (hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Lp.compMeasurePreservingₗᵢ ℝ (s t) (hs t) u)
      (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) • Lp.compMeasurePreservingₗᵢ ℝ (s t) (hs t) u)
      (Ioi (0 : ℝ)) := by
  refine ((exp_neg_integrableOn_Ioi (0 : ℝ) hα).mul_const ‖u‖).mono'
    (((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable).smul hmeas)
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), LinearIsometry.norm_map]
/-- Operator-norm bound `≤ α⁻¹ * ‖u‖` for the `L²` Koopman Laplace resolvent when `0 < α`. -/
theorem norm_koopmanL2Resolvent_le {α : ℝ} (hα : 0 < α) {s : ℝ → Ω → Ω}
    (hs : ∀ t : ℝ, MeasurePreserving (s t) μ μ) (u : Lp ℝ 2 μ) :
    ‖∫ t in Ioi (0 : ℝ), Real.exp (-α * t) • Lp.compMeasurePreservingₗᵢ ℝ (s t) (hs t) u‖ ≤
      α⁻¹ * ‖u‖ := by
  have hexp0 : (∫ t in Ioi (0 : ℝ), Real.exp (-α * t)) = α⁻¹ := by
    simpa only [sub_zero] using integral_exp_neg_shift_Ioi hα 0
  calc ‖∫ t in Ioi (0 : ℝ), Real.exp (-α * t) • Lp.compMeasurePreservingₗᵢ ℝ (s t) (hs t) u‖
      ≤ ∫ t in Ioi (0 : ℝ),
          ‖Real.exp (-α * t) • Lp.compMeasurePreservingₗᵢ ℝ (s t) (hs t) u‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * ‖u‖ :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), LinearIsometry.norm_map]
    _ = α⁻¹ * ‖u‖ := by rw [integral_mul_const, hexp0]
end KoopmanL2Resolvent

/-! ### 3. Green's Function vs. Characteristics Solutions -/
section GreenVsCharacteristics
/-- **Normalized Laplace-Green eigenfunction recovery**: if `0 < lam.re` and `φ : E → ℂ` solves the
Koopman PDE `fderiv ℝ φ (s t x) (f (s t x)) = lam * φ (s t x)` along `s`, then the normalized
source `g = (2 * lam) • φ` recovers `φ x` via
`∫ t in Ioi 0, Complex.exp (-lam * t) * ((2 * lam) * φ (s (-t) x)) = φ x`. -/
theorem greenFunctionSolution_normalized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ → E → E} {f : E → E} {φ : E → ℂ} {lam : ℂ} {x : E} (hlam : 0 < lam.re)
    (hs0 : s 0 x = x) (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r x) (f (s t x)) t)
    (hφ : ∀ t : ℝ, DifferentiableAt ℝ φ (s t x))
    (hpde : ∀ t : ℝ, fderiv ℝ φ (s t x) (f (s t x)) = lam * φ (s t x)) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-lam * t) * ((2 * lam) * φ (s (-t) x)) = φ x := by
  have hchar : ∀ t : ℝ, 0 ≤ t → φ (s (-t) x) = Complex.exp (-lam * t) * φ x := fun t _ ↦ by
    simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using
      (characteristics_solution hs0 hs_ode hφ hpde (-t)).1
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam
  have hrew : (fun t : ℝ ↦ Complex.exp (-lam * t) * ((2 * lam) * φ (s (-t) x))) =
      fun t : ℝ ↦ (2 * lam) * (Complex.exp (-lam * t) * φ (s (-t) x)) := by ext t; ring
  rw [hrew, integral_const_mul, integral_spectralExpansion hlam x hchar]; field_simp [hlam_ne]
/-- **General unit-weight backward-characteristic integral recovery**: for any weight `w : ℝ → ℂ`
with `∫ t in Ioi 0, w t = 1` and any backward characteristic solution
`φ (s (-t) x) = Complex.exp (-lam * t) * φ x`,
`∫ t in Ioi 0, w t * (Complex.exp (lam * t) * φ (s (-t) x)) = φ x`. -/
theorem greenFunctionSolution_weighted_recovery {E : Type*} {s : ℝ → E → E} {φ : E → ℂ}
    {w : ℝ → ℂ} {lam : ℂ} {x : E} (hw : ∫ t in Ioi (0 : ℝ), w t = 1)
    (hchar : ∀ t : ℝ, 0 ≤ t → φ (s (-t) x) = Complex.exp (-lam * t) * φ x) :
    ∫ t in Ioi (0 : ℝ), w t * (Complex.exp (lam * t) * φ (s (-t) x)) = φ x := by
  have hcongr : Set.EqOn (fun t : ℝ ↦ w t * (Complex.exp (lam * t) * φ (s (-t) x)))
      (fun t : ℝ ↦ w t * φ x) (Ioi (0 : ℝ)) := fun t ht ↦ by
    dsimp only; rw [hchar t (le_of_lt ht), ← mul_assoc (Complex.exp (lam * t)), ← Complex.exp_add]
    simp [neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const, hw, one_mul]
/-- **Equivalence of normalized Laplace-Green and hypersurface-characteristic solutions**: when
`0 < lam.re`, `φ` solves `f · ∇φ = lam * φ` along `s`, and `φ` matches boundary data `g₀` on a
hypersurface `S` hit at backward time `T x`, both formulas equal `φ x`. -/
theorem greenCharacteristicsEquivalence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ → E → E} {f : E → E} {S : Set E} {φ g₀ : E → ℂ} {T : E → ℝ} {lam : ℂ} {x : E}
    (hlam : 0 < lam.re) (hs0 : s 0 x = x)
    (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r x) (f (s t x)) t)
    (hφ : ∀ t : ℝ, DifferentiableAt ℝ φ (s t x))
    (hpde : ∀ t : ℝ, fderiv ℝ φ (s t x) (f (s t x)) = lam * φ (s t x))
    (hg₀ : ∀ z ∈ S, φ z = g₀ z) (hT : s (-T x) x ∈ S) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-lam * t) * ((2 * lam) * φ (s (-t) x)) =
      Complex.exp (lam * T x) * g₀ (s (-T x) x) := by
  rw [greenFunctionSolution_normalized hlam hs0 hs_ode hφ hpde]
  exact characteristics_hypersurface_recovery
    (fun t ↦ (characteristics_solution hs0 hs_ode hφ hpde t).1) hg₀ hT
/-- **Unnormalized source counterexample**: for `lam = 1`, `s t x = Real.exp t * x`, and `φ x = x`
on `ℝ`, `φ` solves `fderiv ℝ φ x x = lam * φ x` everywhere, yet `g = φ` at `x = 1` gives
`∫ t in Ioi 0, Complex.exp (-lam * t) * φ (s (-t) 1) = 1 / 2 ≠ φ 1`. -/
theorem greenFunctionSolution_unnormalized_counterexample :
    let lam : ℂ := 1; let s : ℝ → ℝ → ℝ := fun t x ↦ Real.exp t * x
    let φ : ℝ → ℂ := fun x ↦ (x : ℂ)
    0 < lam.re ∧ (∀ x : ℝ, s 0 x = x) ∧
      (∀ (t x : ℝ), HasDerivAt (fun r : ℝ ↦ s r x) (s t x) t) ∧
      (∀ x : ℝ, fderiv ℝ φ x x = lam * φ x) ∧
      (∫ t in Ioi (0 : ℝ), Complex.exp (-lam * t) * φ (s (-t) 1)) = (1 : ℂ) / 2 ∧
      (∫ t in Ioi (0 : ℝ), Complex.exp (-lam * t) * φ (s (-t) 1)) ≠ φ 1 := by
  intro lam s φ
  have hlam : 0 < lam.re := by simp [lam]
  have hpde (x : ℝ) : fderiv ℝ φ x x = lam * φ x := by
    have hd : HasFDerivAt φ Complex.ofRealCLM x := Complex.ofRealCLM.hasFDerivAt
    rw [hd.fderiv]; simp [φ, lam]
  have hchar : ∀ t : ℝ, 0 ≤ t → φ (s (-t) 1) = Complex.exp (-lam * t) * φ 1 := fun t _ ↦ by
    simp [φ, s, lam, Complex.ofReal_exp]
  have hint : (∫ t in Ioi (0 : ℝ), Complex.exp (-lam * t) * φ (s (-t) 1)) = (1 : ℂ) / 2 := by
    rw [integral_spectralExpansion hlam 1 hchar]; norm_num [lam, φ]
  refine ⟨hlam, fun x ↦ by simp [s], fun t x ↦ (Real.hasDerivAt_exp t).mul_const x, hpde, hint, ?_⟩
  rw [hint]; norm_num [φ]
end GreenVsCharacteristics

/-! ### 4. Kernel Unification Theorem and Discrepancy Counterexamples -/

section KernelUnificationStep1
variable {X H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
/-- Linear Green integral solution map `G_map : H₀ →ₗ[ℝ] (X → ℝ)` given by `u x ↦ ⟪g x, u⟫_ℝ`. -/
def greenSolutionMap (g : X → H₀) : H₀ →ₗ[ℝ] (X → ℝ) where
  toFun u x := ⟪g x, u⟫_ℝ
  map_add' u v := funext fun x ↦ inner_add_right (g x) u v
  map_smul' r u := funext fun x ↦ real_inner_smul_right (g x) u r
@[simp, grind =]
theorem greenSolutionMap_apply (g : X → H₀) (u : H₀) (x : X) :
    greenSolutionMap g u x = ⟪g x, u⟫_ℝ := by rfl
/-- Boundedness of point evaluations along `greenSolutionMap g` via Cauchy–Schwarz. -/
theorem greenSolutionMap_eval_bdd (g : X → H₀) (x : X) :
    ∃ κ > (0 : ℝ), ∀ u : H₀, |greenSolutionMap g u x| ≤ κ * ‖u‖ :=
  ⟨‖g x‖ + 1, by positivity, fun u ↦ (abs_real_inner_le_norm (g x) u).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u))⟩
/-- **Operator-energy variational/Green kernel unification (`K^{var} = K^G`)**: when `H₀` is
complete and `greenSolutionMap g` is injective, equipping `H₀` with `rkhsOfContinuousPointEval`
gives a scalar RKHS whose unique Riesz reproducing kernel equals `greenSymmKernel g` identically. -/
theorem kernel_operatorEnergy_eq_greenSymmKernel [CompleteSpace H₀] {g : X → H₀}
    (hg_inj : Function.Injective (greenSolutionMap g)) :
    let inst : RKHS ℝ H₀ X ℝ :=
      rkhsOfContinuousPointEval (greenSolutionMap g) hg_inj (greenSolutionMap_eval_bdd g)
    (∀ x : X, @kerFun ℝ _ X ℝ _ _ H₀ _ _ inst _ _ x 1 = g x) ∧
      (∀ x y : X, @kernel ℝ _ X ℝ _ _ H₀ _ _ inst _ _ x y 1 = greenSymmKernel g x y) := by
  let inst : RKHS ℝ H₀ X ℝ :=
    rkhsOfContinuousPointEval (greenSolutionMap g) hg_inj (greenSolutionMap_eval_bdd g)
  have hkerFun (x : X) : @kerFun ℝ _ X ℝ _ _ H₀ _ _ inst _ _ x 1 = g x :=
    (@reproducing_kerFun_unique ℝ X H₀ _ _ _ _ inst g (fun u z ↦
      (rkhsOfContinuousPointEval_coeCLM_apply (greenSolutionMap g) hg_inj
        (greenSolutionMap_eval_bdd g) u z).symm) x).symm
  refine ⟨hkerFun, fun x y ↦ ?_⟩
  rw [← @inner_kerFun_one_real X H₀ _ _ _ inst y x, hkerFun y, hkerFun x,
    real_inner_comm (g x) (g y), greenSymmKernel_apply]
/-- **Isometric operator-energy RKHS unification**: if `H` is any complete real scalar RKHS on `X`
and `L : H ≃ₗᵢ[ℝ] H₀` satisfies `v x = ⟪g x, L v⟫_ℝ`, then
`kernel H x y 1 = greenSymmKernel g x y`. -/
theorem kernel_operatorEnergy_isometry_eq_greenSymmKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (L : H ≃ₗᵢ[ℝ] H₀) (g : X → H₀)
    (hinv : ∀ (v : H) (x : X), v x = ⟪g x, L v⟫_ℝ) (x y : X) :
    kernel H x y 1 = greenSymmKernel g x y := by
  have hk : ∀ z : X, L.symm (g z) = kerFun H z 1 := reproducing_kerFun_unique _ fun v z ↦ by
    rw [← L.inner_map_map (L.symm (g z)) v, L.apply_symm_apply, ← hinv v z]
  rw [← inner_kerFun_one_real (H := H) y x, ← hk y, ← hk x, L.symm.inner_map_map,
    real_inner_comm (g x) (g y), greenSymmKernel_apply]
end KernelUnificationStep1

section KernelUnificationStep2
/-- 1D constant-speed causal Laplace resolvent kernel on `ℝ`. -/
def constSpeedResolventKernel (c α x y : ℝ) : ℝ :=
  if x ≤ y then c⁻¹ * Real.exp (-(α / c) * (y - x)) else 0
/-- Unfolding formula for `constSpeedResolventKernel`. -/
theorem constSpeedResolventKernel_def (c α x y : ℝ) : constSpeedResolventKernel c α x y =
    if x ≤ y then c⁻¹ * Real.exp (-(α / c) * (y - x)) else 0 := by rfl
@[simp, grind =]
theorem constSpeedResolventKernel_apply (c α x y : ℝ) : constSpeedResolventKernel c α x y =
    if x ≤ y then c⁻¹ * Real.exp (-(α / c) * (y - x)) else 0 := by rfl
/-- 1D backward Green section on `ℝ` for `(c ∂_x - lam)` with `c > 0`, `lam > 0`. -/
def constSpeedGreenSection (c lam x ξ : ℝ) : ℝ :=
  if x ≤ ξ then c⁻¹ * Real.exp (-(lam / c) * (ξ - x)) else 0
/-- Unfolding formula for `constSpeedGreenSection`. -/
theorem constSpeedGreenSection_def (c lam x ξ : ℝ) : constSpeedGreenSection c lam x ξ =
    if x ≤ ξ then c⁻¹ * Real.exp (-(lam / c) * (ξ - x)) else 0 := by rfl
@[simp, grind =]
theorem constSpeedGreenSection_apply (c lam x ξ : ℝ) : constSpeedGreenSection c lam x ξ =
    if x ≤ ξ then c⁻¹ * Real.exp (-(lam / c) * (ξ - x)) else 0 := by rfl
/-- **Exact 1D Green symmetrization convolution**: for `0 < c` and `0 < lam`,
`∫ ξ, constSpeedGreenSection c lam x ξ * constSpeedGreenSection c lam y ξ =
  (2 * c * lam)⁻¹ * Real.exp (-(lam / c) * |x - y|)`. -/
theorem integral_constSpeedGreenSection_mul {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x y : ℝ) :
    (∫ ξ : ℝ, constSpeedGreenSection c lam x ξ * constSpeedGreenSection c lam y ξ) =
      (2 * c * lam)⁻¹ * Real.exp (-(lam / c) * |x - y|) := by
  let m : ℝ := max x y
  let F : ℝ → ℝ := fun ξ ↦ constSpeedGreenSection c lam x ξ * constSpeedGreenSection c lam y ξ
  have hcompl : ∀ ξ ∉ Ici m, F ξ = 0 := fun ξ hξ ↦ by
    rw [mem_Ici, max_le_iff, not_and_or] at hξ; rcases hξ with hx | hy <;> simp [F, *]
  have hsplit : (∫ ξ : ℝ, F ξ) = ∫ ξ in Ioi m, F ξ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Ici_eq_integral_Ioi]
  have habs : (m - x) + (m - y) = |x - y| := by
    rcases le_total x y with hxy | hyx
    · simp [m, max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]
    · simp [m, max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
  have hcongr : Set.EqOn F
      (fun ξ : ℝ ↦ (c⁻¹ ^ 2 * Real.exp (-(lam / c) * |x - y|)) *
        Real.exp (-(2 * lam / c) * (ξ - m))) (Ioi m) := fun ξ hξ ↦ by
    have hx : x ≤ ξ := (le_max_left x y).trans (le_of_lt hξ)
    have hy : y ≤ ξ := (le_max_right x y).trans (le_of_lt hξ)
    simp only [F, constSpeedGreenSection_apply, hx, hy, ↓reduceIte]
    have hexp : Real.exp (-(lam / c) * (ξ - x)) * Real.exp (-(lam / c) * (ξ - y)) =
        Real.exp (-(lam / c) * |x - y|) * Real.exp (-(2 * lam / c) * (ξ - m)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← habs]; congr 1; ring
    calc c⁻¹ * Real.exp (-(lam / c) * (ξ - x)) * (c⁻¹ * Real.exp (-(lam / c) * (ξ - y)))
        = c⁻¹ ^ 2 * (Real.exp (-(lam / c) * (ξ - x)) * Real.exp (-(lam / c) * (ξ - y))) := by ring
      _ = (c⁻¹ ^ 2 * Real.exp (-(lam / c) * |x - y|)) *
            Real.exp (-(2 * lam / c) * (ξ - m)) := by rw [hexp]; ring
  rw [hsplit, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_exp_neg_shift_Ioi (by positivity : 0 < 2 * lam / c) m]
  have hc_ne : c ≠ 0 := hc.ne'; have hlam_ne : lam ≠ 0 := hlam.ne'; field_simp
/-- **Off-diagonal symmetrized resolvent unification**: for all `x ≠ y` and `0 < c`, `0 < lam`,
`(2 * c * lam)⁻¹ * Real.exp (-(lam / c) * |x - y|) =
  (2 * lam)⁻¹ * (constSpeedResolventKernel c lam x y + constSpeedResolventKernel c lam y x)`. -/
theorem constSpeedGreenSymm_eq_symmetrizedResolvent {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {x y : ℝ} (hxy : x ≠ y) :
    (2 * c * lam)⁻¹ * Real.exp (-(lam / c) * |x - y|) =
      (2 * lam)⁻¹ * (constSpeedResolventKernel c lam x y +
        constSpeedResolventKernel c lam y x) := by
  have hc_ne : c ≠ 0 := hc.ne'; have hlam_ne : lam ≠ 0 := hlam.ne'
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · simp only [constSpeedResolventKernel_apply, le_of_lt hlt, not_le.mpr hlt, ↓reduceIte,
      add_zero, abs_of_neg (sub_neg.mpr hlt), neg_sub]; field_simp
  · simp only [constSpeedResolventKernel_apply, le_of_lt hgt, not_le.mpr hgt, ↓reduceIte,
      zero_add, abs_of_pos (sub_pos.mpr hgt)]; field_simp
private lemma intervalIntegral_ite_le_mul {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ ξ in (0 : ℝ)..1, (if ξ ≤ x then (1 : ℝ) else 0) * f ξ) = ∫ ξ in (0 : ℝ)..x, f ξ := by
  let g : ℝ → ℝ := fun ξ ↦ (if ξ ≤ x then (1 : ℝ) else 0) * f ξ
  have h1 : ∀ᵐ ξ ∂volume, ξ ∈ uIoc 0 x → f ξ = g ξ := Eventually.of_forall fun ξ hξ ↦ by
    rw [uIoc_of_le hx.1] at hξ; simp [g, hξ.2]
  have h2 : ∀ᵐ ξ ∂volume, ξ ∈ uIoc x 1 → (0 : ℝ) = g ξ := Eventually.of_forall fun ξ hξ ↦ by
    rw [uIoc_of_le hx.2] at hξ; simp [g, not_le.mpr hξ.1]
  have hi1 := (hf.intervalIntegrable 0 x).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr h1)
  have hi2 := (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr h2)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    ← intervalIntegral.integral_congr_ae h1, ← intervalIntegral.integral_congr_ae h2,
    intervalIntegral.integral_zero, add_zero]
/-- **Literal kernel-unification discrepancy counterexamples**:
(a) `constSpeedResolventKernel 1 α 0 1` depends strictly on `α > lam` (`α = 2` vs. `α = 3`);
(b) `constSpeedResolventKernel 1 2` is causally asymmetric (`K(0, 1) ≠ K(1, 0)`);
(c) for 1D transport `L u = deriv u` (`c = 1, lam = 0`, `u 0 = 0`) on `[0, 1]`, the causal Green
section `G1 x ξ = if ξ ≤ x then 1 else 0` reproduces every `C¹` function `u` with `u 0 = 0` and has
`K^G(1, ξ) = ∫_0^1 G1 1 t * G1 ξ t = ξ` (`ξ ∈ [0, 1]`), whereas the unweighted graph inner product
against `v = id` yields `(∫_0^1 ξ * v ξ) + (∫_0^1 deriv id ξ * deriv v ξ) = 4 / 3 ≠ 1 = v 1`. -/
theorem kernelUnification_literal_counterexample :
    let G1 : ℝ → ℝ → ℝ := fun x ξ ↦ if ξ ≤ x then 1 else 0
    let v : ℝ → ℝ := id
    constSpeedResolventKernel 1 2 0 1 ≠ constSpeedResolventKernel 1 3 0 1 ∧
    constSpeedResolventKernel 1 2 0 1 ≠ constSpeedResolventKernel 1 2 1 0 ∧
    (∀ u : ℝ → ℝ, ContDiff ℝ 1 u → u 0 = 0 → ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ ξ in (0 : ℝ)..1, G1 x ξ * deriv u ξ) = u x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, (∫ ξ in (0 : ℝ)..1, G1 x ξ * deriv v ξ) = v x) ∧
    (∀ ξ ∈ Icc (0 : ℝ) 1, (∫ t in (0 : ℝ)..1, G1 1 t * G1 ξ t) = ξ) ∧
    ((∫ ξ in (0 : ℝ)..1, ξ * v ξ) + ∫ ξ in (0 : ℝ)..1, deriv id ξ * deriv v ξ) = 4 / 3 ∧
    ((∫ ξ in (0 : ℝ)..1, ξ * v ξ) + ∫ ξ in (0 : ℝ)..1, deriv id ξ * deriv v ξ) ≠ v 1 := by
  intro G1 v
  have hrep : ∀ u : ℝ → ℝ, ContDiff ℝ 1 u → u 0 = 0 → ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ ξ in (0 : ℝ)..1, G1 x ξ * deriv u ξ) = u x := fun u hu hu0 x hx ↦ by
    rw [intervalIntegral_ite_le_mul (hu.continuous_deriv le_rfl) hx,
      intervalIntegral.integral_deriv_eq_sub (fun y _ ↦ (hu.differentiable one_ne_zero) y)
        ((hu.continuous_deriv le_rfl).intervalIntegrable 0 x), hu0, sub_zero]
  have hgraph : ((∫ ξ in (0 : ℝ)..1, ξ * v ξ) + ∫ ξ in (0 : ℝ)..1, deriv id ξ * deriv v ξ) =
      4 / 3 := by
    have hsq : (∫ ξ in (0 : ℝ)..1, ξ * v ξ) = 1 / 3 := by
      have heq : (fun ξ : ℝ ↦ ξ * v ξ) = fun ξ : ℝ ↦ ξ ^ 2 := by ext ξ; simp [v, sq]
      rw [heq, integral_pow]; norm_num
    rw [hsq, show (∫ ξ in (0 : ℝ)..1, deriv id ξ * deriv v ξ) = 1 by simp [v]]; norm_num
  refine ⟨?_, ?_, hrep, hrep v contDiff_id rfl, fun ξ hξ ↦ ?_, hgraph, by rw [hgraph]; norm_num [v]⟩
  · simp only [constSpeedResolventKernel_apply, zero_le_one, ↓reduceIte, inv_one, one_mul, div_one,
      sub_zero]; exact ne_of_gt (Real.exp_lt_exp.mpr (by norm_num))
  · simp only [constSpeedResolventKernel_apply, zero_le_one, ↓reduceIte, inv_one, one_mul, div_one,
      sub_zero, show ¬ ((1 : ℝ) ≤ 0) by norm_num]; exact (Real.exp_pos _).ne'
  · have hcongr : ∀ᵐ t ∂volume, t ∈ uIoc 0 1 → G1 1 t * G1 ξ t = G1 ξ t * (1 : ℝ) :=
      Eventually.of_forall fun t ht ↦ by rw [uIoc_of_le zero_le_one] at ht; simp [G1, ht.2]
    rw [intervalIntegral.integral_congr_ae hcongr,
      intervalIntegral_ite_le_mul continuous_const hξ]; simp
end KernelUnificationStep2
end Papers.arxiv_2603_06872
