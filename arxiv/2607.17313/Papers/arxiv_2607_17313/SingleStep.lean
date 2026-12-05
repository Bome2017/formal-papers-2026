module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Aleotti, Davide Bianchi, Florian
   Bossmann, Marco Donatelli, Pietro Maurino, "Iterated graph Laplacian for image restoration
   problems", arXiv:2607.17313, https://arxiv.org/abs/2607.17313. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17313.Hypotheses
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Single Iteration Step and Well-Posedness (`arXiv:2607.17313v1`, Subsection 3.1)

Fixed-reference variational problem $\Phi_{\alpha,z}^q(\cdot; y)$ and minimizer set
$T_{\alpha,z}^q(y)$, convexity, dimension-free sublevel bounds, existence and uniqueness
(Proposition 3.6), and sequential stability with respect to data and reference image
(Corollary 3.7).

## Main declarations

- **Single-step variational problem**: `Papers.arxiv_2607_17313.singleStepFunctional`,
  `Papers.arxiv_2607_17313.singleStepFunctional_nonneg`,
  `Papers.arxiv_2607_17313.singleStepFunctional_zero_eq`,
  `Papers.arxiv_2607_17313.continuous_singleStepFunctional`,
  `Papers.arxiv_2607_17313.convexOn_singleStepFunctional`,
  `Papers.arxiv_2607_17313.singleStepMinimizers`,
  `Papers.arxiv_2607_17313.singleStepFunctional_le_half_norm_sq_of_mem`,
  `Papers.arxiv_2607_17313.sublevel_normQ_two_le_of_jointCoercivity`,
  `Papers.arxiv_2607_17313.singleStepMinimizers_nonempty`,
  `Papers.arxiv_2607_17313.singleStepMinimizers_subsingleton`,
  `Papers.arxiv_2607_17313.existsUnique_singleStepMinimizers`.
- **One-step stability**: `Papers.arxiv_2607_17313.tendsto_of_subseq_cluster_unique`,
  `Papers.arxiv_2607_17313.oneStepStability_normQ_two_le`,
  `Papers.arxiv_2607_17313.oneStepStability_clusterPt`,
  `Papers.arxiv_2607_17313.oneStepStability_subseq`,
  `Papers.arxiv_2607_17313.oneStepStability_tendsto_of_subsingleton`,
  `Papers.arxiv_2607_17313.oneStepStability_tendsto_of_one_lt`.

## Source correspondence

Corresponds to `iterated_graph_Laplacian.tex` Subsection 3.1:
`\label{eq:fixed-graph-functional}`, Proposition 3.6, and Corollary 3.7.

## Formalization Notes

None. The sublevel bound and existence results hold for all $q > 0$
(and uniqueness for all $q > 1$) without assuming $q \le 2$, while the cluster-point inclusion
`oneStepStability_clusterPt` holds without assuming joint coercivity, $q \le 2$, or $0 < \alpha$;
unnecessary hypotheses are omitted to avoid unused propositional binders.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2607_17313

/-! ### 1. Single-Step Variational Functional, Existence, and Uniqueness -/

section SingleStepVariational

variable {P Y : Type*} [Fintype P] [NormedAddCommGroup Y]

/-- Single-step variational functional:
$\Phi_{\alpha,z}^q(x; y) = \frac{1}{2}\|K x - y\|_Y^2 + \alpha \mathcal{R}_z^q(x)$. -/
noncomputable def singleStepFunctional [NormedSpace ℝ Y] (G : SimpleGraph P) (Bc σ q : ℝ)
    (K : (P → ℝ) →ₗ[ℝ] Y) (α : ℝ) (z : P → ℝ) (y : Y) (x : P → ℝ) : ℝ :=
  (1 / 2) * ‖K x - y‖ ^ 2 + α * graphReg G Bc σ q z x

/-- Definitional expansion of `singleStepFunctional`. -/
lemma singleStepFunctional_def [NormedSpace ℝ Y] (G : SimpleGraph P) (Bc σ q : ℝ)
    (K : (P → ℝ) →ₗ[ℝ] Y) (α : ℝ) (z : P → ℝ) (y : Y) (x : P → ℝ) :
    singleStepFunctional G Bc σ q K α z y x =
      (1 / 2) * ‖K x - y‖ ^ 2 + α * graphReg G Bc σ q z x := rfl

@[simp, grind =]
lemma singleStepFunctional_apply [NormedSpace ℝ Y] (G : SimpleGraph P) (Bc σ q : ℝ)
    (K : (P → ℝ) →ₗ[ℝ] Y) (α : ℝ) (z : P → ℝ) (y : Y) (x : P → ℝ) :
    singleStepFunctional G Bc σ q K α z y x =
      (1 / 2) * ‖K x - y‖ ^ 2 + α * graphReg G Bc σ q z x := rfl

/-- Nonnegativity of `singleStepFunctional` for $0 \le \alpha$ and $0 \le q$. -/
lemma singleStepFunctional_nonneg [NormedSpace ℝ Y] (G : SimpleGraph P) (Bc σ : ℝ)
    {q α : ℝ} (hα : 0 ≤ α) (hq : 0 ≤ q) (K : (P → ℝ) →ₗ[ℝ] Y) (z : P → ℝ) (y : Y)
    (x : P → ℝ) : 0 ≤ singleStepFunctional G Bc σ q K α z y x := by
  rw [singleStepFunctional_apply]
  exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (mul_nonneg hα (graphReg_nonneg G Bc σ hq z x))

/-- Evaluation $\Phi_{\alpha,z}^q(0; y) = \frac{1}{2}\|y\|_Y^2$ for $0 < q$. -/
lemma singleStepFunctional_zero_eq [NormedSpace ℝ Y] (G : SimpleGraph P) (Bc σ : ℝ)
    {q : ℝ} (hq : 0 < q) (K : (P → ℝ) →ₗ[ℝ] Y) (α : ℝ) (z : P → ℝ) (y : Y) :
    singleStepFunctional G Bc σ q K α z y 0 = (1 / 2) * ‖y‖ ^ 2 := by
  rw [singleStepFunctional_apply, map_zero, zero_sub, norm_neg, graphReg_zero G Bc σ hq z,
    mul_zero, add_zero]

/-- Continuity of $x \mapsto \Phi_{\alpha,z}^q(x; y)$ for $0 < q$. -/
lemma continuous_singleStepFunctional [NormedSpace ℝ Y] (G : SimpleGraph P) (Bc σ : ℝ)
    {q : ℝ} (hq : 0 < q) (K : (P → ℝ) →ₗ[ℝ] Y) (α : ℝ) (z : P → ℝ) (y : Y) :
    Continuous (singleStepFunctional G Bc σ q K α z y) := by
  have hfn : singleStepFunctional G Bc σ q K α z y =
      fun x ↦ (1 / 2) * ‖K x - y‖ ^ 2 + α * graphReg G Bc σ q z x :=
    funext (singleStepFunctional_apply G Bc σ q K α z y)
  rw [hfn]
  have hdata : Continuous fun x : P → ℝ ↦ (1 / 2 : ℝ) * ‖K x - y‖ ^ 2 :=
    continuous_const.mul
      (((K.continuous_of_finiteDimensional.sub continuous_const).norm).pow 2)
  exact hdata.add (continuous_const.mul (continuous_graphReg G Bc σ hq z))

/-- Convexity of $x \mapsto \Phi_{\alpha,z}^q(x; y)$ on $\mathbb{R}^P$ for $1 \le q$ and
$0 \le \alpha$. -/
theorem convexOn_singleStepFunctional [Nonempty P] [NormedSpace ℝ Y] (G : SimpleGraph P)
    (Bc σ : ℝ) {q α : ℝ} (hq : 1 ≤ q) (hα : 0 ≤ α) (K : (P → ℝ) →ₗ[ℝ] Y)
    (z : P → ℝ) (y : Y) :
    ConvexOn ℝ Set.univ (singleStepFunctional G Bc σ q K α z y) := by
  have hfn : singleStepFunctional G Bc σ q K α z y =
      fun x ↦ (1 / 2) * ‖K x - y‖ ^ 2 + α * graphReg G Bc σ q z x :=
    funext (singleStepFunctional_apply G Bc σ q K α z y)
  rw [hfn]
  have hdata : ConvexOn ℝ Set.univ (fun x : P → ℝ ↦ (1 / 2 : ℝ) * ‖K x - y‖ ^ 2) := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    have hlin : K (a • x₁ + b • x₂) - y = a • (K x₁ - y) + b • (K x₂ - y) := by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
      calc a • K x₁ + b • K x₂ - y
          = a • K x₁ + b • K x₂ - (a + b) • y := by rw [hab, one_smul]
        _ = a • K x₁ - a • y + (b • K x₂ - b • y) := by rw [add_smul]; abel
    have hnorm : ‖K (a • x₁ + b • x₂) - y‖ ≤ a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖ := by
      rw [hlin]
      exact (norm_add_le _ _).trans_eq
        (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq_comb : (a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖) ^ 2 ≤
        a * ‖K x₁ - y‖ ^ 2 + b * ‖K x₂ - y‖ ^ 2 := by
      have hid : a * ‖K x₁ - y‖ ^ 2 + b * ‖K x₂ - y‖ ^ 2 -
          (a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖) ^ 2 =
          a * b * (‖K x₁ - y‖ - ‖K x₂ - y‖) ^ 2 := by
        have h1 : a = 1 - b := by linarith
        rw [h1]; ring
      have hnonneg : 0 ≤ a * b * (‖K x₁ - y‖ - ‖K x₂ - y‖) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    have hsq : ‖K (a • x₁ + b • x₂) - y‖ ^ 2 ≤ a * ‖K x₁ - y‖ ^ 2 + b * ‖K x₂ - y‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq_comb
    simp only [smul_eq_mul]
    linarith
  exact hdata.add ((convexOn_graphReg G Bc σ hq z).smul hα)

/-- Set of single-step minimizers:
$T_{\alpha,z}^q(y) = \mathrm{argmin}_{x \in \mathbb{R}^P} \Phi_{\alpha,z}^q(x; y)$. -/
def singleStepMinimizers [NormedSpace ℝ Y] (G : SimpleGraph P) (Bc σ q : ℝ)
    (K : (P → ℝ) →ₗ[ℝ] Y) (α : ℝ) (z : P → ℝ) (y : Y) : Set (P → ℝ) :=
  {x | IsMinOn (singleStepFunctional G Bc σ q K α z y) Set.univ x}

/-- Definitional expansion of `singleStepMinimizers`. -/
lemma singleStepMinimizers_def [NormedSpace ℝ Y] (G : SimpleGraph P) (Bc σ q : ℝ)
    (K : (P → ℝ) →ₗ[ℝ] Y) (α : ℝ) (z : P → ℝ) (y : Y) :
    singleStepMinimizers G Bc σ q K α z y =
      {x | IsMinOn (singleStepFunctional G Bc σ q K α z y) Set.univ x} := rfl

@[simp, grind =]
lemma mem_singleStepMinimizers_iff [NormedSpace ℝ Y] (G : SimpleGraph P) (Bc σ q : ℝ)
    (K : (P → ℝ) →ₗ[ℝ] Y) (α : ℝ) (z : P → ℝ) (y : Y) (x : P → ℝ) :
    x ∈ singleStepMinimizers G Bc σ q K α z y ↔
      ∀ u : P → ℝ,
        singleStepFunctional G Bc σ q K α z y x ≤ singleStepFunctional G Bc σ q K α z y u := by
  simp only [singleStepMinimizers, Set.mem_ofPred_eq, isMinOn_iff, Set.mem_univ, forall_true_left]

/-- Energy bound $\Phi_{\alpha,z}^q(x; y) \le \frac{1}{2}\|y\|_Y^2$ for every single-step
minimizer $x \in T_{\alpha,z}^q(y)$ when $0 < q$. -/
lemma singleStepFunctional_le_half_norm_sq_of_mem [NormedSpace ℝ Y] (G : SimpleGraph P)
    (Bc σ : ℝ) {q : ℝ} (hq : 0 < q) (K : (P → ℝ) →ₗ[ℝ] Y) (α : ℝ) (z : P → ℝ) (y : Y)
    {x : P → ℝ} (hx : x ∈ singleStepMinimizers G Bc σ q K α z y) :
    singleStepFunctional G Bc σ q K α z y x ≤ (1 / 2) * ‖y‖ ^ 2 :=
  ((mem_singleStepMinimizers_iff G Bc σ q K α z y x).mp hx 0).trans_eq
    (singleStepFunctional_zero_eq G Bc σ hq K α z y)

/-- Dimension-free sublevel norm bound:
$\Phi_{\alpha,z}^q(x; y) \le M$ implies
$\|x\|_2 \le C_J \bigl(\sqrt{2 M} + \|y\|_Y + (q M / \alpha)^{1/q}\bigr)$. -/
theorem sublevel_normQ_two_le_of_jointCoercivity [NormedSpace ℝ Y]
    {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y} {CJ MK α : ℝ}
    (hJ : JointCoercivity G Bc σ q K CJ MK) (hq : 0 < q) (hα : 0 < α)
    {z : P → ℝ} {y : Y} {x : P → ℝ} {M : ℝ}
    (hM : singleStepFunctional G Bc σ q K α z y x ≤ M) :
    normQ 2 x ≤ CJ * (Real.sqrt (2 * M) + ‖y‖ + (q * M / α) ^ (1 / q)) := by
  have hdata_le : (1 / 2) * ‖K x - y‖ ^ 2 ≤ M := by
    have hreg_nn : 0 ≤ α * graphReg G Bc σ q z x :=
      mul_nonneg hα.le (graphReg_nonneg G Bc σ hq.le z x)
    linarith [singleStepFunctional_apply G Bc σ q K α z y x]
  have hres_sq : ‖K x - y‖ ^ 2 ≤ 2 * M := by linarith
  have hres : ‖K x - y‖ ≤ Real.sqrt (2 * M) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hres_sq
  have hKu : ‖K x‖ ≤ Real.sqrt (2 * M) + ‖y‖ := by
    calc ‖K x‖ = ‖(K x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖K x - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ Real.sqrt (2 * M) + ‖y‖ := add_le_add hres le_rfl
  have hreg_le : α * graphReg G Bc σ q z x ≤ M := by
    have hdata_nn : 0 ≤ (1 / 2 : ℝ) * ‖K x - y‖ ^ 2 := by positivity
    linarith [singleStepFunctional_apply G Bc σ q K α z y x]
  have hlap_pow : (normQ q (gaussianLaplacian G Bc σ z x)) ^ q ≤ q * M / α := by
    rw [graphReg_apply] at hreg_le
    calc (normQ q (gaussianLaplacian G Bc σ z x)) ^ q
        = (q / α) * (α * ((1 / q) * (normQ q (gaussianLaplacian G Bc σ z x)) ^ q)) := by
          field_simp [hq.ne', hα.ne']
      _ ≤ (q / α) * M := mul_le_mul_of_nonneg_left hreg_le (by positivity)
      _ = q * M / α := by ring
  have hlap : normQ q (gaussianLaplacian G Bc σ z x) ≤ (q * M / α) ^ (1 / q) := by
    have hnn := normQ_nonneg q (gaussianLaplacian G Bc σ z x)
    calc normQ q (gaussianLaplacian G Bc σ z x)
        = ((normQ q (gaussianLaplacian G Bc σ z x)) ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul hnn, mul_one_div_cancel hq.ne', Real.rpow_one]
      _ ≤ (q * M / α) ^ (1 / q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hnn q) hlap_pow (by positivity)
  calc normQ 2 x
      ≤ CJ * (‖K x‖ + normQ q (gaussianLaplacian G Bc σ z x)) := hJ.coercive x z
    _ ≤ CJ * ((Real.sqrt (2 * M) + ‖y‖) + (q * M / α) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left (add_le_add hKu hlap) hJ.pos_CJ.le
    _ = CJ * (Real.sqrt (2 * M) + ‖y‖ + (q * M / α) ^ (1 / q)) := by ring

/-- Existence of a minimizer for $\Phi_{\alpha,z}^q(\cdot; y)$ under joint coercivity for
$0 < q$ and $0 < \alpha$. -/
theorem singleStepMinimizers_nonempty [Nonempty P] [NormedSpace ℝ Y]
    {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y} {CJ MK : ℝ}
    (hJ : JointCoercivity G Bc σ q K CJ MK) (hq : 0 < q) {α : ℝ} (hα : 0 < α)
    (z : P → ℝ) (y : Y) :
    (singleStepMinimizers G Bc σ q K α z y).Nonempty := by
  let M : ℝ := singleStepFunctional G Bc σ q K α z y 0
  have hR : ∀ x ∈ (Set.univ : Set (P → ℝ)),
      singleStepFunctional G Bc σ q K α z y x ≤ M →
      normQ 2 x ≤ CJ * (Real.sqrt (2 * M) + ‖y‖ + (q * M / α) ^ (1 / q)) :=
    fun _ _ hle ↦ sublevel_normQ_two_le_of_jointCoercivity hJ hq hα hle
  obtain ⟨x, _, hx_min⟩ := exists_isMinOn_of_sublevel_bounded isClosed_univ
    (continuous_singleStepFunctional G Bc σ hq K α z y) (Set.mem_univ 0) hR
  exact ⟨x, (mem_singleStepMinimizers_iff G Bc σ q K α z y x).mpr fun u ↦ hx_min (Set.mem_univ u)⟩

/-- Uniqueness of the single-step minimizer for $1 < q$. -/
theorem singleStepMinimizers_subsingleton [Nonempty P] [InnerProductSpace ℝ Y]
    {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y} {CJ MK : ℝ}
    (hJ : JointCoercivity G Bc σ q K CJ MK) (hq : 1 < q) {α : ℝ} (hα : 0 < α)
    (z : P → ℝ) (y : Y) :
    (singleStepMinimizers G Bc σ q K α z y).Subsingleton := by
  intro x₁ hx₁ x₂ hx₂
  by_contra hne
  have hq0 : 0 < q := zero_lt_one.trans hq
  let u : P → ℝ := x₁ - x₂
  have hu : u ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < ‖K u‖ + normQ q (gaussianLaplacian G Bc σ z u) := by
    have hnorm2 : 0 < normQ 2 u := (normQ_pos_iff (by norm_num : (0 : ℝ) < 2)).mpr hu
    have hcoer := hJ.coercive u z
    nlinarith [hJ.pos_CJ]
  let m : P → ℝ := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hpar : (1 / 2 : ℝ) * ‖K m - y‖ ^ 2 + (1 / 8 : ℝ) * ‖K u‖ ^ 2 =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖K x₁ - y‖ ^ 2) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖K x₂ - y‖ ^ 2) := by
    have hlaw := parallelogram_law_with_norm ℝ (K x₁ - y) (K x₂ - y)
    have hadd : (K x₁ - y) + (K x₂ - y) = (2 : ℝ) • (K m - y) := by
      simp only [m, map_add, map_smul]
      module
    have hsub : (K x₁ - y) - (K x₂ - y) = K u := by
      simp only [u, map_sub, sub_sub_sub_cancel_right]
    rw [hadd, hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow] at hlaw
    linarith
  have hreg_le : graphReg G Bc σ q z m ≤
      (1 / 2 : ℝ) * graphReg G Bc σ q z x₁ + (1 / 2 : ℝ) * graphReg G Bc σ q z x₂ := by
    have hc := (convexOn_graphReg G Bc σ hq.le z).2 (Set.mem_univ x₁) (Set.mem_univ x₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa only [m, smul_eq_mul] using hc
  have hstrict : singleStepFunctional G Bc σ q K α z y m <
      (1 / 2 : ℝ) * singleStepFunctional G Bc σ q K α z y x₁ +
        (1 / 2 : ℝ) * singleStepFunctional G Bc σ q K α z y x₂ := by
    by_cases hKu : K u = 0
    · have hlap_pos : 0 < normQ q (gaussianLaplacian G Bc σ z u) := by
        rw [hKu, norm_zero, zero_add] at hpos; exact hpos
      have hlap_ne : gaussianLaplacian G Bc σ z u ≠ 0 := by
        intro hz
        rw [hz, normQ_zero hq0] at hlap_pos
        exact lt_irrefl 0 hlap_pos
      have hreg_lt : graphReg G Bc σ q z m <
          (1 / 2 : ℝ) * graphReg G Bc σ q z x₁ + (1 / 2 : ℝ) * graphReg G Bc σ q z x₂ := by
        have hs := strictConvexOn_graphReg_segment G Bc σ hq z hlap_ne
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        simpa only [m, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hs
      have hαreg : α * graphReg G Bc σ q z m <
          (1 / 2 : ℝ) * (α * graphReg G Bc σ q z x₁) +
            (1 / 2 : ℝ) * (α * graphReg G Bc σ q z x₂) := by
        nlinarith [mul_lt_mul_of_pos_left hreg_lt hα]
      simp only [singleStepFunctional_apply]
      nlinarith [sq_nonneg ‖K u‖]
    · have hKu_pos : 0 < (1 / 8 : ℝ) * ‖K u‖ ^ 2 := by
        have h : 0 < ‖K u‖ := norm_pos_iff.mpr hKu
        positivity
      simp only [singleStepFunctional_apply]
      nlinarith [mul_le_mul_of_nonneg_left hreg_le hα.le]
  have hle₁ := (mem_singleStepMinimizers_iff G Bc σ q K α z y x₁).mp hx₁ m
  have hle₂ := (mem_singleStepMinimizers_iff G Bc σ q K α z y x₂).mp hx₂ m
  linarith

/-- Existence and uniqueness of the single-step minimizer for $1 < q$. -/
theorem existsUnique_singleStepMinimizers [Nonempty P] [InnerProductSpace ℝ Y]
    {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y} {CJ MK : ℝ}
    (hJ : JointCoercivity G Bc σ q K CJ MK) (hq : 1 < q) {α : ℝ} (hα : 0 < α)
    (z : P → ℝ) (y : Y) :
    ∃! x : P → ℝ, x ∈ singleStepMinimizers G Bc σ q K α z y := by
  obtain ⟨x, hx⟩ := singleStepMinimizers_nonempty hJ (zero_lt_one.trans hq) hα z y
  have hsub := singleStepMinimizers_subsingleton hJ hq hα z y
  exact ⟨x, hx, fun u hu ↦ hsub hu hx⟩

end SingleStepVariational

/-! ### 2. One-Step Stability -/

section OneStepStability

/-- A sequence in a topological space converges to $b$ whenever every strictly increasing
subsequence admits a further strictly increasing subsequence converging to $b$. -/
theorem tendsto_of_subseq_cluster_unique {α : Type*} [TopologicalSpace α]
    {x : ℕ → α} {b : α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun j ↦ x (φ (ψ j))) atTop (nhds b)) :
    Tendsto x atTop (nhds b) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ρ, hρ, hcomp⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, _, hconv⟩ := h (ns ∘ ρ) hcomp
  exact ⟨ρ ∘ ψ, hconv⟩

private lemma tendsto_singleStepFunctional_comp {P Y : Type*} [Fintype P] [Nonempty P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : SimpleGraph P) (Bc : ℝ) {σ q : ℝ}
    (K : (P → ℝ) →ₗ[ℝ] Y) (hσ : 0 < σ) (hq : 1 ≤ q) (α : ℝ)
    {z_j : ℕ → P → ℝ} {z : P → ℝ} {y_j : ℕ → Y} {y : Y} {u_j : ℕ → P → ℝ} {u : P → ℝ}
    (hz : Tendsto z_j atTop (nhds z)) (hy : Tendsto y_j atTop (nhds y))
    (hu : Tendsto u_j atTop (nhds u)) :
    Tendsto (fun j ↦ singleStepFunctional G Bc σ q K α (z_j j) (y_j j) (u_j j))
      atTop (nhds (singleStepFunctional G Bc σ q K α z y u)) := by
  have hfn : (fun j ↦ singleStepFunctional G Bc σ q K α (z_j j) (y_j j) (u_j j)) =
      fun j ↦ (1 / 2) * ‖K (u_j j) - y_j j‖ ^ 2 + α * graphReg G Bc σ q (z_j j) (u_j j) :=
    funext fun j ↦ singleStepFunctional_apply G Bc σ q K α (z_j j) (y_j j) (u_j j)
  rw [hfn, singleStepFunctional_apply]
  have hKu : Tendsto (fun j ↦ K (u_j j)) atTop (nhds (K u)) :=
    K.continuous_of_finiteDimensional.continuousAt.tendsto.comp hu
  have hdata : Tendsto (fun j ↦ (1 / 2 : ℝ) * ‖K (u_j j) - y_j j‖ ^ 2)
      atTop (nhds ((1 / 2 : ℝ) * ‖K u - y‖ ^ 2)) :=
    tendsto_const_nhds.mul (((hKu.sub hy).norm).pow 2)
  have hreg : Tendsto (fun j ↦ α * graphReg G Bc σ q (z_j j) (u_j j))
      atTop (nhds (α * graphReg G Bc σ q z u)) :=
    tendsto_const_nhds.mul (tendsto_graphReg G Bc hσ hq hz hu)
  exact hdata.add hreg

variable {P Y : Type*} [Fintype P] [NormedAddCommGroup Y]

/-- Uniform dimension-free bound on single-step minimizers:
if $\|y_m\|_Y \le M_y$ for all $m$, then every minimizer $x_m \in T_{\alpha,z_m}^q(y_m)$ satisfies
$\|x_m\|_2 \le C_J \bigl(2 M_y + (q (M_y^2 / 2) / \alpha)^{1/q}\bigr)$. -/
theorem oneStepStability_normQ_two_le [NormedSpace ℝ Y]
    {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y} {CJ MK α : ℝ}
    (hJ : JointCoercivity G Bc σ q K CJ MK) (hq : 0 < q) (hα : 0 < α)
    {y_m : ℕ → Y} {z_m x_m : ℕ → P → ℝ} {My : ℝ}
    (hy : ∀ m, ‖y_m m‖ ≤ My)
    (hx : ∀ m, x_m m ∈ singleStepMinimizers G Bc σ q K α (z_m m) (y_m m)) :
    ∀ m, normQ 2 (x_m m) ≤ CJ * (2 * My + (q * (My ^ 2 / 2) / α) ^ (1 / q)) := by
  intro m
  have hMy_nn : 0 ≤ My := (norm_nonneg (y_m m)).trans (hy m)
  have hle : singleStepFunctional G Bc σ q K α (z_m m) (y_m m) (x_m m) ≤ My ^ 2 / 2 := by
    have h0 := singleStepFunctional_le_half_norm_sq_of_mem G Bc σ hq K α (z_m m) (y_m m) (hx m)
    have hsq : ‖y_m m‖ ^ 2 ≤ My ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hy m) 2
    linarith
  have hsub := sublevel_normQ_two_le_of_jointCoercivity hJ hq hα hle
  have hsqrt : Real.sqrt (2 * (My ^ 2 / 2)) = My := by
    rw [show 2 * (My ^ 2 / 2) = My ^ 2 by ring, Real.sqrt_sq hMy_nn]
  calc normQ 2 (x_m m)
      ≤ CJ * (Real.sqrt (2 * (My ^ 2 / 2)) + ‖y_m m‖ + (q * (My ^ 2 / 2) / α) ^ (1 / q)) := hsub
    _ ≤ CJ * (My + My + (q * (My ^ 2 / 2) / α) ^ (1 / q)) := by
        rw [hsqrt]
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (hy m)) le_rfl)
          hJ.pos_CJ.le
    _ = CJ * (2 * My + (q * (My ^ 2 / 2) / α) ^ (1 / q)) := by ring

/-- Every cluster point of single-step minimizers $x_m \in T_{\alpha,z_m}^q(y_m)$ along
$y_m \to y$ and $\|z_m - z\|_\infty \to 0$ belongs to $T_{\alpha,z}^q(y)$. -/
theorem oneStepStability_clusterPt [Nonempty P] [NormedSpace ℝ Y]
    {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y} {α : ℝ}
    (hσ : 0 < σ) (hq : 1 ≤ q)
    {y_m : ℕ → Y} {y : Y} {z_m : ℕ → P → ℝ} {z : P → ℝ} {x_m : ℕ → P → ℝ} {b : P → ℝ}
    (hb : MapClusterPt b atTop x_m)
    (hy : Tendsto y_m atTop (nhds y))
    (hz : Tendsto (fun m ↦ normInfty (z_m m - z)) atTop (nhds 0))
    (hx : ∀ m, x_m m ∈ singleStepMinimizers G Bc σ q K α (z_m m) (y_m m)) :
    b ∈ singleStepMinimizers G Bc σ q K α z y := by
  obtain ⟨φ, hφ, hconv⟩ := hb.tendsto_subseq
  have hz_tend : Tendsto z_m atTop (nhds z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [normInfty_sub_eq_dist] using hz
  have hz_sub : Tendsto (fun j ↦ z_m (φ j)) atTop (nhds z) := hz_tend.comp hφ.tendsto_atTop
  have hy_sub : Tendsto (fun j ↦ y_m (φ j)) atTop (nhds y) := hy.comp hφ.tendsto_atTop
  rw [mem_singleStepMinimizers_iff]
  intro x
  have hlhs := tendsto_singleStepFunctional_comp G Bc K hσ hq α hz_sub hy_sub hconv
  have hrhs := tendsto_singleStepFunctional_comp G Bc K hσ hq α hz_sub hy_sub
    (tendsto_const_nhds (x := x))
  refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun j ↦ ?_)
  exact (mem_singleStepMinimizers_iff G Bc σ q K α (z_m (φ j)) (y_m (φ j)) (x_m (φ j))).mp
    (hx (φ j)) x

/-- Subsequential convergence of single-step minimizers $x_m \in T_{\alpha,z_m}^q(y_m)$ to a
minimizer $b \in T_{\alpha,z}^q(y)$ (`\label{cor:one-step-stability}`, part (i)). -/
theorem oneStepStability_subseq [Nonempty P] [NormedSpace ℝ Y]
    {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y} {CJ MK α : ℝ}
    (hJ : JointCoercivity G Bc σ q K CJ MK) (hσ : 0 < σ) (hq : 1 ≤ q) (hα : 0 < α)
    {y_m : ℕ → Y} {y : Y} {z_m : ℕ → P → ℝ} {z : P → ℝ} {x_m : ℕ → P → ℝ}
    (hy : Tendsto y_m atTop (nhds y))
    (hz : Tendsto (fun m ↦ normInfty (z_m m - z)) atTop (nhds 0))
    (hx : ∀ m, x_m m ∈ singleStepMinimizers G Bc σ q K α (z_m m) (y_m m))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ b ∈ singleStepMinimizers G Bc σ q K α z y,
      Tendsto (fun j ↦ x_m (φ (ψ j))) atTop (nhds b) := by
  have hy_bdd : Bornology.IsBounded (Set.range y_m) := Metric.isBounded_range_of_tendsto y_m hy
  obtain ⟨My, hMy_ball⟩ := hy_bdd.subset_closedBall 0
  have hMy : ∀ m, ‖y_m m‖ ≤ My := fun m ↦ by
    simpa only [mem_closedBall_zero_iff] using hMy_ball (Set.mem_range_self m)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hx_norm2 := oneStepStability_normQ_two_le hJ hq0 hα hMy hx
  let R2 : ℝ := CJ * (2 * My + (q * (My ^ 2 / 2) / α) ^ (1 / q))
  let R : ℝ := (Fintype.card P : ℝ) ^ (1 / 2 : ℝ) * R2
  have hx_ball : ∀ k, x_m (φ k) ∈ Metric.closedBall (0 : P → ℝ) R := fun k ↦ by
    rw [mem_closedBall_zero_iff, ← normInfty_eq_norm]
    exact (normInfty_le_card_rpow_mul_normQ (by norm_num : (0 : ℝ) < 2) (x_m (φ k))).trans
      (mul_le_mul_of_nonneg_left (hx_norm2 (φ k)) (by positivity))
  obtain ⟨b, _, ψ, hψ, hconv⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hx_ball
  have hb_cluster : MapClusterPt b atTop x_m :=
    hconv.mapClusterPt.of_comp (hφ.comp hψ).tendsto_atTop
  exact ⟨ψ, hψ, b, oneStepStability_clusterPt hσ hq hb_cluster hy hz hx, hconv⟩

/-- Whole-sequence convergence of single-step minimizers whenever the limit minimizer set
$T_{\alpha,z}^q(y)$ is a subsingleton. -/
theorem oneStepStability_tendsto_of_subsingleton [Nonempty P] [NormedSpace ℝ Y]
    {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y} {CJ MK α : ℝ}
    (hJ : JointCoercivity G Bc σ q K CJ MK) (hσ : 0 < σ) (hq : 1 ≤ q) (hα : 0 < α)
    {y_m : ℕ → Y} {y : Y} {z_m : ℕ → P → ℝ} {z : P → ℝ} {x_m : ℕ → P → ℝ}
    (hy : Tendsto y_m atTop (nhds y))
    (hz : Tendsto (fun m ↦ normInfty (z_m m - z)) atTop (nhds 0))
    (hx : ∀ m, x_m m ∈ singleStepMinimizers G Bc σ q K α (z_m m) (y_m m))
    (hsub : (singleStepMinimizers G Bc σ q K α z y).Subsingleton) :
    ∃ b : P → ℝ, singleStepMinimizers G Bc σ q K α z y = {b} ∧ Tendsto x_m atTop (nhds b) := by
  obtain ⟨b, hb⟩ := singleStepMinimizers_nonempty hJ (zero_lt_one.trans_le hq) hα z y
  refine ⟨b, hsub.eq_singleton_of_mem hb, tendsto_of_subseq_cluster_unique fun φ hφ ↦ ?_⟩
  obtain ⟨ψ, hψ, b', hb', hconv⟩ := oneStepStability_subseq hJ hσ hq hα hy hz hx hφ
  rw [hsub hb' hb] at hconv
  exact ⟨ψ, hψ, hconv⟩

/-- Whole-sequence convergence of single-step minimizers to the unique minimizer when $1 < q$
(`\label{cor:one-step-stability}`, part (ii)). -/
theorem oneStepStability_tendsto_of_one_lt [Nonempty P] [InnerProductSpace ℝ Y]
    {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y} {CJ MK : ℝ}
    (hJ : JointCoercivity G Bc σ q K CJ MK) (hσ : 0 < σ) (hq : 1 < q) {α : ℝ} (hα : 0 < α)
    {y_m : ℕ → Y} {y : Y} {z_m : ℕ → P → ℝ} {z : P → ℝ} {x_m : ℕ → P → ℝ}
    (hy : Tendsto y_m atTop (nhds y))
    (hz : Tendsto (fun m ↦ normInfty (z_m m - z)) atTop (nhds 0))
    (hx : ∀ m, x_m m ∈ singleStepMinimizers G Bc σ q K α (z_m m) (y_m m)) :
    ∃ b : P → ℝ, singleStepMinimizers G Bc σ q K α z y = {b} ∧ Tendsto x_m atTop (nhds b) :=
  oneStepStability_tendsto_of_subsingleton hJ hσ hq.le hα hy hz hx
    (singleStepMinimizers_subsingleton hJ hq hα z y)

end OneStepStability

end Papers.arxiv_2607_17313
