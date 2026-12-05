module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bethan Evans, Jared Tanner, "Theory of
   Minimal Weight Perturbations in Deep Networks and its Applications for Low-Rank Activated
   Backdoor Attacks", arXiv:2601.16880 (v2), https://arxiv.org/abs/2601.16880. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2601_16880.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Multi-Layer Perturbation Monotonicity, Margin-Lipschitz Robustness, and Parameter Jacobians

This module formalizes Section 4 (`margin.tex`), Appendix A.6 (`appendix_proofs.tex:325-336`),
Appendix B (`appendix_proofs.tex:338-392`), the single-layer Lipschitz bounds of Section 6.2
(`experiment_multi.tex:187-190`, together with the 3-layer `relu` counterexample to placing the
layer product inside the spectral norm), the Euclidean pruning threshold bound of Section 7.3
(`experiment_use_case.tex:130-132`), and the restricted parameter-space Lipschitz and central
finite-difference theory of Appendix E (`appendix.tex:735-781`) from Bethan Evans and Jared
Tanner, *Theory of Minimal Weight Perturbations in Deep Networks and its Applications for Low-Rank
Activated Backdoor Attacks* (`arXiv:2601.16880v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_16880.feasibleLayerPerturbations`,
  `Papers.arxiv_2601_16880.minLayerPerturbationENNReal`,
  `Papers.arxiv_2601_16880.minLayerPerturbationNorm`,
  `Papers.arxiv_2601_16880.thm_multi_layer_perturbation_mono_ennreal`,
  `Papers.arxiv_2601_16880.thm_multi_layer_perturbation_mono`: feasible multi-layer weight
  perturbations supported on a layer subset `m ⊆ Fin M` and monotonicity of the minimal total
  perturbation norm as the allowed layer set expands (`n ⊆ m`).
* `Papers.arxiv_2601_16880.rpow_abs_sub_le_two_mul_add`,
  `Papers.arxiv_2601_16880.abs_sub_le_two_rpow_mul_rpow_add`: pairwise `ℓ_p` coordinate
  difference inequalities `|b - a|^p ≤ 2^{p-1} (|a|^p + |b|^p)` for `1 ≤ p`.
* `Papers.arxiv_2601_16880.thm_margin_robustness_lp`,
  `Papers.arxiv_2601_16880.thm_margin_certified_robust_lp`,
  `Papers.arxiv_2601_16880.thm_margin_robustness_network_lp`,
  `Papers.arxiv_2601_16880.thm_margin_robustness_network_l2`: architecture-general and
  feedforward-network parameter-perturbation margin robustness bounds under the `ℓ_p` and `ℓ_2`
  norms, together with certified classification invariance below the margin threshold.
* `Papers.arxiv_2601_16880.lipschitzWith_singleLayerLinear`,
  `Papers.arxiv_2601_16880.downstreamLinearMatrix`,
  `Papers.arxiv_2601_16880.thm_margin_robustness_singleLayer_linear`,
  `Papers.arxiv_2601_16880.downstreamOpNormProd`,
  `Papers.arxiv_2601_16880.lipschitzWith_downstreamMapVec_of_oneLipschitz`,
  `Papers.arxiv_2601_16880.thm_margin_robustness_singleLayer_oneLipschitz`,
  `Papers.arxiv_2601_16880.thm_margin_robustness_singleLayer_productNorm_counterexample`,
  `Papers.arxiv_2601_16880.logitMargin_le_sqrt_two_mul_norm_sub`: single-layer Frobenius
  Lipschitz constants (exact product norm `‖W_M ⋯ W_{N+1}‖_2` for linear `σ = id`, repaired
  factorized product `∏_{i=N+1}^M ‖W_i‖_2` for general `1`-Lipschitz activations `σ`, and a
  compiling 3-layer `relu` counterexample refuting the product-inside-the-norm claim for nonlinear
  `1`-Lipschitz activations).
* `Papers.arxiv_2601_16880.coordProj`, `Papers.arxiv_2601_16880.coordProjMatrix`,
  `Papers.arxiv_2601_16880.restrictedParamLipschitz`,
  `Papers.arxiv_2601_16880.jacobian_topSingularValue_eq_opNorm`,
  `Papers.arxiv_2601_16880.restricted_jacobian_topSingularValue_eq_opNorm`,
  `Papers.arxiv_2601_16880.hasFDerivAt_restricted_param`,
  `Papers.arxiv_2601_16880.centralFiniteDiff_affine_eq`: coordinate support projectors,
  restricted parameter-space Lipschitz constant and top singular value identities, restricted
  Fréchet derivative chain rule, and exactness of central finite differences on affine maps.

## Source correspondence

* Theorem A.2 (`\label{multi}`, `appendix_proofs.tex:325-336`):
  `feasibleLayerPerturbations_mono`, `thm_multi_layer_perturbation_mono_ennreal`,
  `thm_multi_layer_perturbation_mono`, `thm_multi_layer_perturbation_mono_l2`.
* Pairwise `ℓ_p` difference inequality (`appendix_proofs.tex:365-369`):
  `rpow_abs_sub_le_two_mul_add`, `abs_sub_le_two_rpow_mul_rpow_add`.
* Theorem 4.1 (`\label{robustness}`, `\label{margin_eqn1}`, `margin.tex:14-34`,
  `appendix_proofs.tex:342-392`, `experiment_use_case.tex:130-132`):
  `thm_margin_robustness_lp`, `thm_margin_robustness_lp_of_lt`,
  `thm_margin_certified_robust_lp`, `thm_margin_robustness_network_lp`,
  `thm_margin_robustness_network_l2`, `logitMargin_le_sqrt_two_mul_norm_sub`.
* Single-layer Lipschitz constant (`experiment_multi.tex:187-190`):
  `lipschitzWith_singleLayerLinear`, `downstreamLinearMatrix`,
  `thm_margin_robustness_singleLayer_linear`, `downstreamOpNormProd`,
  `lipschitzWith_downstreamMapVec_of_oneLipschitz`,
  `thm_margin_robustness_singleLayer_oneLipschitz`,
  `thm_margin_robustness_singleLayer_productNorm_counterexample`.
* Appendix E (`\label{ap_lip}`, `appendix.tex:735-781`):
  `coordProj`, `coordProjMatrix`, `restrictedParamLipschitz`,
  `restrictedParamLipschitz_affine_eq_opNorm`, `jacobian_topSingularValue_eq_opNorm`,
  `restricted_jacobian_topSingularValue_eq_opNorm`, `hasFDerivAt_restricted_param`,
  `centralFiniteDiff_affine_eq`.
-/

public section

namespace Papers.arxiv_2601_16880

open scoped ENNReal NNReal Matrix

/-! ### 1. Multi-Layer Perturbation Monotonicity -/

section MultiLayerPerturbation

variable {M s : ℕ} [NeZero M] {dims : ℕ → ℕ}

/-- Set of multi-layer weight perturbations `Δθ` supported on the layer subset `m ⊆ Fin M` that
map the input batch `X` to the target batch output `Y_tilde`. -/
def feasibleLayerPerturbations (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    (m : Set (Fin M)) : Set (LayerWeights M dims) :=
  {Δθ | (∀ l ∉ m, Δθ l = 0) ∧ evalBatch (θ + Δθ) σ X = Y_tilde}

theorem feasibleLayerPerturbations_def (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    (m : Set (Fin M)) :
    feasibleLayerPerturbations θ σ X Y_tilde m =
      {Δθ | (∀ l ∉ m, Δθ l = 0) ∧ evalBatch (θ + Δθ) σ X = Y_tilde} := by rfl

@[simp, grind =]
theorem mem_feasibleLayerPerturbations_iff {θ : LayerWeights M dims} {σ : ℝ → ℝ}
    {X : Matrix (Fin (dims 0)) (Fin s) ℝ}
    {Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ}
    {m : Set (Fin M)} {Δθ : LayerWeights M dims} :
    Δθ ∈ feasibleLayerPerturbations θ σ X Y_tilde m ↔
      (∀ l ∉ m, Δθ l = 0) ∧ evalBatch (θ + Δθ) σ X = Y_tilde := by rfl

/-- Expanding the allowed set of perturbed layers from `n` to `m` (`n ⊆ m`) enlarges the feasible
set of weight perturbations, since any perturbation supported on `n` has zero blocks outside `m`. -/
theorem feasibleLayerPerturbations_mono (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    {n m : Set (Fin M)} (hnm : n ⊆ m) :
    feasibleLayerPerturbations θ σ X Y_tilde n ⊆
      feasibleLayerPerturbations θ σ X Y_tilde m := by
  intro Δθ hΔ
  rw [mem_feasibleLayerPerturbations_iff] at hΔ ⊢
  exact ⟨fun l hlm ↦ hΔ.1 l fun hln ↦ hlm (hnm hln), hΔ.2⟩

/-- A single-layer perturbation `singleLayerDelta N ΔW` belongs to `feasibleLayerPerturbations`
for any layer set `m` containing `N` whenever `perturbLayer θ N ΔW` realizes `Y_tilde`. -/
theorem singleLayerDelta_mem_feasibleLayerPerturbations {θ : LayerWeights M dims} {σ : ℝ → ℝ}
    {X : Matrix (Fin (dims 0)) (Fin s) ℝ}
    {Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ}
    {m : Set (Fin M)} {N : Fin M} (hN : N ∈ m)
    {ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ}
    (heval : evalBatch (perturbLayer θ N ΔW) σ X = Y_tilde) :
    singleLayerDelta N ΔW ∈ feasibleLayerPerturbations θ σ X Y_tilde m := by
  rw [mem_feasibleLayerPerturbations_iff, ← perturbLayer_def]
  refine ⟨fun l hlm ↦ singleLayerDelta_of_ne (fun hEq ↦ by subst hEq; exact hlm hN) ΔW, heval⟩

/-- Minimal total `ℓ_p` parameter perturbation norm in `ℝ≥0∞` required to achieve batch output
`Y_tilde` when modifying only layers in `m` (equal to `⊤` if infeasible). -/
noncomputable def minLayerPerturbationENNReal (p : ℝ) (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    (m : Set (Fin M)) : ℝ≥0∞ :=
  ⨅ Δθ ∈ feasibleLayerPerturbations θ σ X Y_tilde m, ENNReal.ofReal (weightNormLp p Δθ)

theorem minLayerPerturbationENNReal_def (p : ℝ) (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    (m : Set (Fin M)) :
    minLayerPerturbationENNReal p θ σ X Y_tilde m =
      ⨅ Δθ ∈ feasibleLayerPerturbations θ σ X Y_tilde m,
        ENNReal.ofReal (weightNormLp p Δθ) := by rfl

/-- Minimal total `ℓ_p` parameter perturbation norm in `ℝ` over feasible perturbations supported
on the layer subset `m`. -/
noncomputable def minLayerPerturbationNorm (p : ℝ) (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    (m : Set (Fin M)) : ℝ :=
  sInf (weightNormLp p '' feasibleLayerPerturbations θ σ X Y_tilde m)

theorem minLayerPerturbationNorm_def (p : ℝ) (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    (m : Set (Fin M)) :
    minLayerPerturbationNorm p θ σ X Y_tilde m =
      sInf (weightNormLp p '' feasibleLayerPerturbations θ σ X Y_tilde m) := by rfl

omit [NeZero M] in
private theorem bddBelow_image_weightNormLp {p : ℝ} (hp : 1 ≤ p)
    (A : Set (LayerWeights M dims)) :
    BddBelow (weightNormLp p '' A) :=
  ⟨0, by rintro _ ⟨Δθ, -, rfl⟩; exact weightNormLp_nonneg hp Δθ⟩

theorem minLayerPerturbationNorm_nonneg {p : ℝ} (hp : 1 ≤ p) (θ : LayerWeights M dims)
    (σ : ℝ → ℝ) (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ) (m : Set (Fin M)) :
    0 ≤ minLayerPerturbationNorm p θ σ X Y_tilde m := by
  rw [minLayerPerturbationNorm_def]
  apply Real.sInf_nonneg
  rintro _ ⟨Δθ, -, rfl⟩
  exact weightNormLp_nonneg hp Δθ

/-- Unconditional extended-real multi-layer perturbation monotonicity: allowing perturbations on a
larger subset of layers `m ⊇ n` cannot increase the minimal required total perturbation norm. -/
theorem thm_multi_layer_perturbation_mono_ennreal (p : ℝ) (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    {n m : Set (Fin M)} (hnm : n ⊆ m) :
    minLayerPerturbationENNReal p θ σ X Y_tilde m ≤
      minLayerPerturbationENNReal p θ σ X Y_tilde n :=
  biInf_mono (feasibleLayerPerturbations_mono θ σ X Y_tilde hnm)

/-- Real-valued multi-layer perturbation monotonicity: when `1 ≤ p` and the target output `Y_tilde`
is feasible using layers in `n`, allowing perturbations across any superset `m ⊇ n` yields a
minimal `ℓ_p` perturbation norm less than or equal to that over `n`. -/
theorem thm_multi_layer_perturbation_mono {p : ℝ} (hp : 1 ≤ p) (θ : LayerWeights M dims)
    (σ : ℝ → ℝ) (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    {n m : Set (Fin M)} (hnm : n ⊆ m)
    (hne : (feasibleLayerPerturbations θ σ X Y_tilde n).Nonempty) :
    minLayerPerturbationNorm p θ σ X Y_tilde m ≤
      minLayerPerturbationNorm p θ σ X Y_tilde n := by
  rw [minLayerPerturbationNorm_def, minLayerPerturbationNorm_def]
  exact csInf_le_csInf
    (bddBelow_image_weightNormLp hp _)
    (hne.image (weightNormLp p))
    (Set.image_mono (feasibleLayerPerturbations_mono θ σ X Y_tilde hnm))

/-- Euclidean (`p = 2`, layerwise Frobenius) specialization of multi-layer perturbation
monotonicity. -/
theorem thm_multi_layer_perturbation_mono_l2 (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    {n m : Set (Fin M)} (hnm : n ⊆ m)
    (hne : (feasibleLayerPerturbations θ σ X Y_tilde n).Nonempty) :
    minLayerPerturbationNorm 2 θ σ X Y_tilde m ≤
      minLayerPerturbationNorm 2 θ σ X Y_tilde n :=
  thm_multi_layer_perturbation_mono (by norm_num) θ σ X Y_tilde hnm hne

/-- Any feasible single-layer update `ΔW` at a layer `N ∈ m` upper-bounds the multi-layer minimal
Euclidean perturbation norm over `m` by its Frobenius norm `‖ΔW‖_F`. -/
theorem minLayerPerturbationNorm_two_le_frobenius {θ : LayerWeights M dims} {σ : ℝ → ℝ}
    {X : Matrix (Fin (dims 0)) (Fin s) ℝ}
    {Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ}
    {m : Set (Fin M)} {N : Fin M} (hN : N ∈ m)
    {ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ}
    (heval : evalBatch (perturbLayer θ N ΔW) σ X = Y_tilde) :
    open scoped Matrix.Norms.Frobenius in
    minLayerPerturbationNorm 2 θ σ X Y_tilde m ≤ ‖ΔW‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [minLayerPerturbationNorm_def, ← weightNormLp_two_singleLayerDelta (M := M) N ΔW]
  exact csInf_le (bddBelow_image_weightNormLp (by norm_num) _)
    ⟨singleLayerDelta N ΔW, singleLayerDelta_mem_feasibleLayerPerturbations hN heval, rfl⟩

end MultiLayerPerturbation

/-! ### 2. Pairwise `ℓ_p` Coordinate Difference Inequalities -/

/-- For `1 ≤ p` and real scalars `a, b`, convexity of `t ↦ t^p` on `[0, ∞)` gives
`|b - a|^p ≤ 2^{p-1} (|a|^p + |b|^p)`. -/
theorem rpow_abs_sub_le_two_mul_add {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |b - a| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have htri : |b - a| ≤ |a| + |b| := by
    calc
      |b - a| = |b + -a| := by ring_nf
      _ ≤ |b| + |-a| := abs_add_le b (-a)
      _ = |a| + |b| := by rw [abs_neg, add_comm]
  have hmid : ((1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b|) ^ p ≤
      (1 / 2 : ℝ) * |a| ^ p + (1 / 2 : ℝ) * |b| ^ p :=
    (convexOn_rpow hp).2 (abs_nonneg a) (abs_nonneg b)
      (by positivity) (by positivity) (by norm_num)
  have htwo : (2 : ℝ) ^ p * (1 / 2 : ℝ) = (2 : ℝ) ^ (p - 1) := by
    have hsplit : p = (p - 1) + 1 := by ring
    conv_lhs => rw [hsplit, Real.rpow_add two_pos (p - 1) 1, Real.rpow_one]
    ring
  calc
    |b - a| ^ p ≤ (|a| + |b|) ^ p := Real.rpow_le_rpow (abs_nonneg _) htri hp0
    _ = (2 * ((1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b|)) ^ p := by ring_nf
    _ = (2 : ℝ) ^ p * ((1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b|) ^ p :=
      Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ p * ((1 / 2 : ℝ) * |a| ^ p + (1 / 2 : ℝ) * |b| ^ p) := by
      gcongr
    _ = ((2 : ℝ) ^ p * (1 / 2 : ℝ)) * (|a| ^ p + |b| ^ p) := by ring
    _ = (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by rw [htwo]

/-- Rooted pairwise `ℓ_p` coordinate difference bound
`|b - a| ≤ 2^{(p-1)/p} (|a|^p + |b|^p)^{1/p}` for `1 ≤ p`. -/
theorem abs_sub_le_two_rpow_mul_rpow_add {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |b - a| ≤ (2 : ℝ) ^ ((p - 1) / p) * (|a| ^ p + |b| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hinv_nonneg : 0 ≤ 1 / p := by positivity
  have hpow := Real.rpow_le_rpow (by positivity) (rpow_abs_sub_le_two_mul_add hp a b) hinv_nonneg
  have hlhs : (|b - a| ^ p) ^ (1 / p) = |b - a| := by
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hrhs : ((2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p)) ^ (1 / p) =
      (2 : ℝ) ^ ((p - 1) / p) * (|a| ^ p + |b| ^ p) ^ (1 / p) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div]
  rwa [hlhs, hrhs] at hpow

/-! ### 3. Margin-Lipschitz `ℓ_p` Robustness Bound and Network Instantiations -/

/-- Any two distinct coordinates `t, w` of a vector `v ∈ ℓ_p` (`1 ≤ p`, `p ≠ ⊤`) satisfy
`|v_w - v_t| ≤ 2^{(p.toReal-1)/p.toReal} ‖v‖_p`. -/
theorem abs_sub_ofLp_le_two_rpow_mul_norm {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    [hfact : Fact (1 ≤ p)] (hp : p ≠ ⊤) (v : PiLp p (fun _ : ι ↦ ℝ)) {t w : ι}
    (htw : w ≠ t) :
    |v.ofLp w - v.ofLp t| ≤ (2 : ℝ) ^ ((p.toReal - 1) / p.toReal) * ‖v‖ := by
  classical
  have hp1 : 1 ≤ p.toReal := by
    have hle := ENNReal.toReal_mono hp hfact.out
    simpa using hle
  have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
  have hnorm : ‖v‖ = (∑ i : ι, |v.ofLp i| ^ p.toReal) ^ (1 / p.toReal) := by
    rw [PiLp.norm_eq_sum hp_pos]
    simp only [Real.norm_eq_abs]
  have hpair : |v.ofLp t| ^ p.toReal + |v.ofLp w| ^ p.toReal ≤ ∑ i : ι, |v.ofLp i| ^ p.toReal := by
    have hsp : |v.ofLp t| ^ p.toReal + |v.ofLp w| ^ p.toReal =
        ∑ i ∈ ({t, w} : Finset ι), |v.ofLp i| ^ p.toReal := by
      rw [Finset.sum_pair htw.symm]
    rw [hsp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p.toReal
  have hpair_rpow : (|v.ofLp t| ^ p.toReal + |v.ofLp w| ^ p.toReal) ^ (1 / p.toReal) ≤ ‖v‖ := by
    rw [hnorm]
    exact Real.rpow_le_rpow (by positivity) hpair (by positivity)
  calc
    |v.ofLp w - v.ofLp t| ≤
        (2 : ℝ) ^ ((p.toReal - 1) / p.toReal) *
          (|v.ofLp t| ^ p.toReal + |v.ofLp w| ^ p.toReal) ^ (1 / p.toReal) :=
      abs_sub_le_two_rpow_mul_rpow_add hp1 (v.ofLp t) (v.ofLp w)
    _ ≤ (2 : ℝ) ^ ((p.toReal - 1) / p.toReal) * ‖v‖ := by gcongr

/-- Output-space `ℓ_p` margin perturbation bound: if a perturbed logit vector `y_tilde` has
nonpositive class-`t` margin, then `logitMargin y t ht ≤ 2^{(p-1)/p} ‖y_tilde - y‖_p`. -/
theorem logitMargin_le_two_rpow_mul_norm_sub {c : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (y y_tilde : Fin c → ℝ) (t : Fin c) (ht : (Finset.univ.erase t).Nonempty)
    (hmis : logitMargin y_tilde t ht ≤ 0) :
    logitMargin y t ht ≤
      (2 : ℝ) ^ ((p - 1) / p) * ‖WithLp.toLp (ENNReal.ofReal p) (y_tilde - y)‖ := by
  obtain ⟨w, hwt, hwle⟩ := (logitMargin_nonpos_iff y_tilde t ht).mp hmis
  let Δy : PiLp (ENNReal.ofReal p) (fun _ : Fin c ↦ ℝ) :=
    WithLp.toLp (ENNReal.ofReal p) (y_tilde - y)
  have hstep : logitMargin y t ht ≤ Δy.ofLp w - Δy.ofLp t := by
    have hmargin := logitMargin_le_sub y ht hwt
    have hdiff : y t - y w ≤ (y_tilde w - y w) - (y_tilde t - y t) := by linarith
    exact hmargin.trans hdiff
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hne : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hnorm := abs_sub_ofLp_le_two_rpow_mul_norm hne Δy hwt
  rw [htoReal] at hnorm
  exact hstep.trans ((le_abs_self _).trans hnorm)

/-- Euclidean (`p = 2`) output-space consistency of the margin bound: whenever a perturbed logit
vector `y_tilde` changes or ties the top class (`logitMargin y_tilde t ht ≤ 0`), the clean margin
satisfies `logitMargin y t ht ≤ √2 ‖y_tilde - y‖_2`. -/
theorem logitMargin_le_sqrt_two_mul_norm_sub {c : ℕ} (y y_tilde : Fin c → ℝ) (t : Fin c)
    (ht : (Finset.univ.erase t).Nonempty) (hmis : logitMargin y_tilde t ht ≤ 0) :
    logitMargin y t ht ≤
      Real.sqrt 2 * ‖(WithLp.toLp 2 (y_tilde - y) : EuclideanSpace ℝ (Fin c))‖ := by
  have hlp := logitMargin_le_two_rpow_mul_norm_sub (p := 2) (by norm_num) y y_tilde t ht hmis
  have hsqrt : (2 : ℝ) ^ (((2 : ℝ) - 1) / 2) = Real.sqrt 2 := by
    rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hnorm : ‖WithLp.toLp (ENNReal.ofReal 2) (y_tilde - y)‖ =
      ‖(WithLp.toLp 2 (y_tilde - y) : EuclideanSpace ℝ (Fin c))‖ := by
    have haux : ∀ q : ℝ≥0∞, q = 2 →
        ‖WithLp.toLp q (y_tilde - y)‖ =
          ‖(WithLp.toLp 2 (y_tilde - y) : EuclideanSpace ℝ (Fin c))‖ := by
      rintro _ rfl
      rfl
    exact haux (ENNReal.ofReal 2) (by norm_num)
  rwa [hsqrt, hnorm] at hlp

/-- Margin-Lipschitz `ℓ_p` robustness bound for arbitrary parameterized architectures (`1 ≤ p`,
`p ≠ ⊤`): if `h : ℓ_p(Θ) → ℓ_p(Fin c)` is `L_θ`-Lipschitz and perturbed parameters `θ_hat` assign
some competitor class `w ≠ t` logit at least that of class `t`, then
`logitMargin (h θ) t ht ≤ 2^{(p.toReal - 1) / p.toReal} L_θ ‖θ_hat - θ‖_p`. -/
theorem thm_margin_robustness_lp {Θ : Type*} [Fintype Θ] {c : ℕ} {p : ℝ≥0∞}
    [hfact : Fact (1 ≤ p)] (hp : p ≠ ⊤) {L_θ : ℝ≥0}
    {h : PiLp p (fun _ : Θ ↦ ℝ) → PiLp p (fun _ : Fin c ↦ ℝ)}
    (hLip : LipschitzWith L_θ h) (θ θ_hat : PiLp p (fun _ : Θ ↦ ℝ))
    (t : Fin c) (ht : (Finset.univ.erase t).Nonempty)
    (hmis : ∃ w ≠ t, (h θ_hat).ofLp t ≤ (h θ_hat).ofLp w) :
    logitMargin (h θ).ofLp t ht ≤
      (2 : ℝ) ^ ((p.toReal - 1) / p.toReal) * (L_θ : ℝ) * ‖θ_hat - θ‖ := by
  obtain ⟨w, hwt, _⟩ := hmis
  have hnonpos : logitMargin (h θ_hat).ofLp t ht ≤ 0 :=
    (logitMargin_nonpos_iff (h θ_hat).ofLp t ht).mpr ⟨w, hwt, ‹_›⟩
  have hstep : logitMargin (h θ).ofLp t ht ≤
      (h θ_hat - h θ).ofLp w - (h θ_hat - h θ).ofLp t := by
    have hmargin := logitMargin_le_sub (h θ).ofLp ht hwt
    have hle : (h θ_hat).ofLp t ≤ (h θ_hat).ofLp w := ‹_›
    have hdiff : (h θ).ofLp t - (h θ).ofLp w ≤
        ((h θ_hat).ofLp w - (h θ).ofLp w) - ((h θ_hat).ofLp t - (h θ).ofLp t) := by linarith
    exact hmargin.trans hdiff
  have hout : logitMargin (h θ).ofLp t ht ≤
      (2 : ℝ) ^ ((p.toReal - 1) / p.toReal) * ‖h θ_hat - h θ‖ :=
    hstep.trans ((le_abs_self _).trans (abs_sub_ofLp_le_two_rpow_mul_norm hp (h θ_hat - h θ) hwt))
  have hdist : ‖h θ_hat - h θ‖ ≤ (L_θ : ℝ) * ‖θ_hat - θ‖ := by
    simpa only [dist_eq_norm] using hLip.dist_le_mul θ_hat θ
  calc
    logitMargin (h θ).ofLp t ht ≤ (2 : ℝ) ^ ((p.toReal - 1) / p.toReal) * ‖h θ_hat - h θ‖ :=
      hout
    _ ≤ (2 : ℝ) ^ ((p.toReal - 1) / p.toReal) * ((L_θ : ℝ) * ‖θ_hat - θ‖) := by gcongr
    _ = (2 : ℝ) ^ ((p.toReal - 1) / p.toReal) * (L_θ : ℝ) * ‖θ_hat - θ‖ := by ring

/-- Strict-misclassification specialization of `thm_margin_robustness_lp` when some class `w ≠ t`
strictly overtakes `t` at `θ_hat`. -/
theorem thm_margin_robustness_lp_of_lt {Θ : Type*} [Fintype Θ] {c : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {L_θ : ℝ≥0}
    {h : PiLp p (fun _ : Θ ↦ ℝ) → PiLp p (fun _ : Fin c ↦ ℝ)}
    (hLip : LipschitzWith L_θ h) (θ θ_hat : PiLp p (fun _ : Θ ↦ ℝ))
    {t w : Fin c} (ht : (Finset.univ.erase t).Nonempty) (hwt : w ≠ t)
    (hlt : (h θ_hat).ofLp t < (h θ_hat).ofLp w) :
    logitMargin (h θ).ofLp t ht ≤
      (2 : ℝ) ^ ((p.toReal - 1) / p.toReal) * (L_θ : ℝ) * ‖θ_hat - θ‖ :=
  thm_margin_robustness_lp hp hLip θ θ_hat t ht ⟨w, hwt, hlt.le⟩

/-- Contrapositive certified parameter-perturbation robustness: if
`2^{(p.toReal - 1) / p.toReal} L_θ ‖θ_hat - θ‖_p < logitMargin (h θ) t ht`, then `θ_hat` preserves
a strictly positive margin for class `t` (and therefore strictly predicts class `t` over all
`w ≠ t`). -/
theorem thm_margin_certified_robust_lp {Θ : Type*} [Fintype Θ] {c : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {L_θ : ℝ≥0}
    {h : PiLp p (fun _ : Θ ↦ ℝ) → PiLp p (fun _ : Fin c ↦ ℝ)}
    (hLip : LipschitzWith L_θ h) (θ θ_hat : PiLp p (fun _ : Θ ↦ ℝ))
    (t : Fin c) (ht : (Finset.univ.erase t).Nonempty)
    (hsafe : (2 : ℝ) ^ ((p.toReal - 1) / p.toReal) * (L_θ : ℝ) * ‖θ_hat - θ‖ <
      logitMargin (h θ).ofLp t ht) :
    0 < logitMargin (h θ_hat).ofLp t ht ∧ ∀ w ≠ t, (h θ_hat).ofLp w < (h θ_hat).ofLp t := by
  have hpos : 0 < logitMargin (h θ_hat).ofLp t ht := by
    by_contra hle
    push Not at hle
    have hmis := (logitMargin_nonpos_iff (h θ_hat).ofLp t ht).mp hle
    have hbound := thm_margin_robustness_lp hp hLip θ θ_hat t ht hmis
    linarith
  exact ⟨hpos, (logitMargin_pos_iff (h θ_hat).ofLp t ht).mp hpos⟩

/-- Reconstruct `LayerWeights M dims` from a flattened `PiLp p` parameter vector. -/
def unflattenWeightsLp {M : ℕ} {dims : ℕ → ℕ} (p : ℝ≥0∞)
    (v : PiLp p (fun _ : WeightCoord M dims ↦ ℝ)) : LayerWeights M dims :=
  fun l ↦ Matrix.of fun i j ↦ v.ofLp ⟨l, (i, j)⟩

theorem unflattenWeightsLp_def {M : ℕ} {dims : ℕ → ℕ} (p : ℝ≥0∞)
    (v : PiLp p (fun _ : WeightCoord M dims ↦ ℝ)) :
    unflattenWeightsLp p v = fun l ↦ Matrix.of fun i j ↦ v.ofLp ⟨l, (i, j)⟩ := by rfl

@[simp, grind =]
theorem unflattenWeightsLp_apply {M : ℕ} {dims : ℕ → ℕ} (p : ℝ≥0∞)
    (v : PiLp p (fun _ : WeightCoord M dims ↦ ℝ))
    (l : Fin M) (i : Fin (dims (l.1 + 1))) (j : Fin (dims l.1)) :
    unflattenWeightsLp p v l i j = v.ofLp ⟨l, (i, j)⟩ := by rfl

@[simp, grind =]
theorem unflattenWeightsLp_flattenWeightsLp {M : ℕ} {dims : ℕ → ℕ} (p : ℝ≥0∞)
    (θ : LayerWeights M dims) :
    unflattenWeightsLp p (flattenWeightsLp p θ) = θ := by
  funext l
  ext i j
  simp

@[simp, grind =]
theorem flattenWeightsLp_unflattenWeightsLp {M : ℕ} {dims : ℕ → ℕ} (p : ℝ≥0∞)
    (v : PiLp p (fun _ : WeightCoord M dims ↦ ℝ)) :
    flattenWeightsLp p (unflattenWeightsLp p v) = v := by
  ext ⟨l, i, j⟩
  simp

/-- Instantiation of the `ℓ_p` margin-Lipschitz robustness bound on `M`-layer feedforward networks
(`LayerWeights M dims`): if the flattened parameter-to-logit map at sample `x` is `L_θ`-Lipschitz
under `ℓ_p` (`1 ≤ p`, `p ≠ ⊤`) and `θ_hat` changes the predicted class from `t`, then
`outputMargin θ σ x t ht ≤ 2^{(p.toReal - 1) / p.toReal} L_θ ‖θ_hat - θ‖_p`. -/
theorem thm_margin_robustness_network_lp {M : ℕ} [NeZero M] {dims : ℕ → ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {L_θ : ℝ≥0} (σ : ℝ → ℝ) (x : Fin (dims 0) → ℝ)
    (hLip : LipschitzWith L_θ
      (fun v : PiLp p (fun _ : WeightCoord M dims ↦ ℝ) ↦
        WithLp.toLp p (evalSample (unflattenWeightsLp p v) σ x)))
    (θ θ_hat : LayerWeights M dims) (t : Fin (dims M))
    (ht : (Finset.univ.erase t).Nonempty)
    (hmis : ∃ w ≠ t, evalSample θ_hat σ x t ≤ evalSample θ_hat σ x w) :
    outputMargin θ σ x t ht ≤
      (2 : ℝ) ^ ((p.toReal - 1) / p.toReal) * (L_θ : ℝ) * weightNormLp p.toReal (θ_hat - θ) := by
  have hmis' : ∃ w ≠ t,
      (WithLp.toLp p
        (evalSample (unflattenWeightsLp p (flattenWeightsLp p θ_hat)) σ x)).ofLp t ≤
      (WithLp.toLp p
        (evalSample (unflattenWeightsLp p (flattenWeightsLp p θ_hat)) σ x)).ofLp w := by
    simpa only [unflattenWeightsLp_flattenWeightsLp] using hmis
  have hbound := thm_margin_robustness_lp hp hLip
    (flattenWeightsLp p θ) (flattenWeightsLp p θ_hat) t ht hmis'
  have hofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp
  have hnorm_eq : ‖flattenWeightsLp p θ_hat - flattenWeightsLp p θ‖ =
      weightNormLp p.toReal (θ_hat - θ) := by
    rw [weightNormLp_def, ← flattenWeightsLp_sub, hofReal]
  simpa only [unflattenWeightsLp_flattenWeightsLp, ← outputMargin_def, hnorm_eq] using hbound

/-- Euclidean (`p = 2`) feedforward-network margin-Lipschitz robustness bound:
`outputMargin θ σ x t ht ≤ √2 L_θ ‖θ_hat - θ‖_2` whenever `θ_hat` alters the predicted class. -/
theorem thm_margin_robustness_network_l2 {M : ℕ} [NeZero M] {dims : ℕ → ℕ} {L_θ : ℝ≥0}
    (σ : ℝ → ℝ) (x : Fin (dims 0) → ℝ)
    (hLip : LipschitzWith L_θ
      (fun v : EuclideanSpace ℝ (WeightCoord M dims) ↦
        (WithLp.toLp 2 (evalSample (unflattenWeightsLp 2 v) σ x) :
          EuclideanSpace ℝ (Fin (dims M)))))
    (θ θ_hat : LayerWeights M dims) (t : Fin (dims M))
    (ht : (Finset.univ.erase t).Nonempty)
    (hmis : ∃ w ≠ t, evalSample θ_hat σ x t ≤ evalSample θ_hat σ x w) :
    outputMargin θ σ x t ht ≤ Real.sqrt 2 * (L_θ : ℝ) * weightNormLp 2 (θ_hat - θ) := by
  have hbound := thm_margin_robustness_network_lp (p := 2) ENNReal.ofNat_ne_top σ x hLip θ θ_hat t
    ht hmis
  rw [ENNReal.toReal_ofNat] at hbound
  have hsqrt : (2 : ℝ) ^ (((2 : ℝ) - 1) / 2) = Real.sqrt 2 := by
    rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  rwa [hsqrt] at hbound

/-! ### 4. Single-Layer Linear-Network Lipschitz Constant -/

/-- Spectral-to-Frobenius operator norm bound `‖W‖_2 ≤ ‖W‖_F` on finite real matrices. -/
theorem l2_opNorm_le_frobenius_norm {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖W.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖W‖ := by
  open scoped Matrix.Norms.Frobenius in
  have hsvd := Matrix.l2_opNorm_le_sqrt_sum_sq_entries W
  have hfrob : ‖W‖ = Real.sqrt (∑ i : Fin m, ∑ j : Fin d, W i j ^ 2) := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rwa [hfrob]

/-- Single-layer bilinear weight-to-logit map `W ↦ A (W z)` is Lipschitz with respect to the
Frobenius norm on `W` with constant `‖A‖_2 ‖z‖_2`. -/
theorem lipschitzWith_singleLayerLinear {c m d : ℕ} (A : Matrix (Fin c) (Fin m) ℝ)
    (z : Fin d → ℝ) :
    open scoped Matrix.Norms.Frobenius in
    LipschitzWith
      (‖A.toEuclideanLin.toContinuousLinearMap‖₊ *
        ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖₊)
      (fun W : Matrix (Fin m) (Fin d) ℝ ↦
        (WithLp.toLp 2 (A *ᵥ (W *ᵥ z)) : EuclideanSpace ℝ (Fin c))) := by
  open scoped Matrix.Norms.Frobenius in
  apply LipschitzWith.of_dist_le_mul
  intro W₁ W₂
  rw [NNReal.coe_mul, coe_nnNorm, coe_nnNorm, dist_eq_norm, dist_eq_norm]
  let zE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 z
  have hdiff : (WithLp.toLp 2 (A *ᵥ (W₁ *ᵥ z)) : EuclideanSpace ℝ (Fin c)) -
      WithLp.toLp 2 (A *ᵥ (W₂ *ᵥ z)) =
      A.toEuclideanLin.toContinuousLinearMap
        ((W₁ - W₂).toEuclideanLin.toContinuousLinearMap zE) := by
    ext i
    simp [zE, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_sub]
  rw [hdiff]
  calc
    ‖A.toEuclideanLin.toContinuousLinearMap
        ((W₁ - W₂).toEuclideanLin.toContinuousLinearMap zE)‖ ≤
        ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          ‖(W₁ - W₂).toEuclideanLin.toContinuousLinearMap zE‖ :=
      A.toEuclideanLin.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          (‖(W₁ - W₂).toEuclideanLin.toContinuousLinearMap‖ * ‖zE‖) := by
      gcongr
      exact (W₁ - W₂).toEuclideanLin.toContinuousLinearMap.le_opNorm zE
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * (‖W₁ - W₂‖ * ‖zE‖) := by
      gcongr
      exact l2_opNorm_le_frobenius_norm (W₁ - W₂)
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖zE‖ * ‖W₁ - W₂‖ := by ring

/-- Downstream product matrix `W_M ⋯ W_{N+1}` of an `M`-layer linear (`σ = id`) network after
layer `N`. -/
noncomputable def downstreamLinearMatrix {M : ℕ} {dims : ℕ → ℕ} (θ : LayerWeights M dims)
    (N : Fin M) : Matrix (Fin (dims M)) (Fin (dims (N.1 + 1))) ℝ :=
  downstreamMap θ id N 1

theorem downstreamLinearMatrix_def {M : ℕ} {dims : ℕ → ℕ} (θ : LayerWeights M dims)
    (N : Fin M) :
    downstreamLinearMatrix θ N = downstreamMap θ id N 1 := by rfl

@[simp, grind =]
theorem downstreamLinearMatrix_last {M' : ℕ} {dims : ℕ → ℕ}
    (θ : LayerWeights (M' + 1) dims) :
    downstreamLinearMatrix θ (Fin.last M') =
      Fin.val_last M' ▸ (1 : Matrix (Fin (dims (M' + 1))) (Fin (dims (M' + 1))) ℝ) := by
  rw [downstreamLinearMatrix_def, downstreamMap_last]

private theorem downstreamMap_id_eq_mul_aux {M' : ℕ} {dims : ℕ → ℕ}
    (θ : LayerWeights (M' + 1) dims) (rem k : ℕ) (hk : k < M' + 1) (hrem : M' - k = rem) :
    ∀ {s : ℕ} (Z : Matrix (Fin (dims (k + 1))) (Fin s) ℝ),
      downstreamMap θ id ⟨k, hk⟩ Z = downstreamLinearMatrix θ ⟨k, hk⟩ * Z := by
  induction rem generalizing k with
  | zero =>
      intro s Z
      have hkM : k = M' := by omega
      subst hkM
      have hlast : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
      rw [downstreamLinearMatrix_def]
      have h1 : ∀ (N : Fin (k + 1)), N = Fin.last k →
          ∀ (Z' : Matrix (Fin (dims (N.1 + 1))) (Fin s) ℝ),
            downstreamMap θ id N Z' = downstreamMap θ id N 1 * Z' := by
        rintro _ rfl Z'
        rw [downstreamMap_last, downstreamMap_last, Matrix.one_mul]
      exact h1 ⟨k, hk⟩ hlast Z
  | succ d ih =>
      intro s Z
      have hk1 : k + 1 < M' + 1 := by omega
      have hstepZ := downstreamMap_step θ id ⟨k, hk⟩ hk1 Z
      have hstep1 := downstreamMap_step θ id ⟨k, hk⟩ hk1
        (1 : Matrix (Fin (dims (k + 1))) (Fin (dims (k + 1))) ℝ)
      simp only [entrywiseAct_id, Matrix.mul_one] at hstepZ hstep1
      rw [hstepZ, downstreamLinearMatrix_def, hstep1]
      change downstreamMap θ id ⟨k + 1, hk1⟩ (θ ⟨k + 1, hk1⟩ * Z) =
        downstreamMap θ id ⟨k + 1, hk1⟩ (θ ⟨k + 1, hk1⟩) * Z
      rw [ih (k + 1) hk1 (by omega) (θ ⟨k + 1, hk1⟩ * Z),
        ih (k + 1) hk1 (by omega) (θ ⟨k + 1, hk1⟩), Matrix.mul_assoc]

/-- For identity activations (`σ = id`), `downstreamMap θ id N Z` equals matrix multiplication by
`downstreamLinearMatrix θ N`. -/
theorem downstreamMap_id_eq_mul {M s : ℕ} {dims : ℕ → ℕ} (θ : LayerWeights M dims)
    (N : Fin M) (Z : Matrix (Fin (dims (N.1 + 1))) (Fin s) ℝ) :
    downstreamMap θ id N Z = downstreamLinearMatrix θ N * Z := by
  cases M with
  | zero => exact Fin.elim0 N
  | succ M' =>
      obtain ⟨k, hk⟩ := N
      exact downstreamMap_id_eq_mul_aux θ (M' - k) k hk rfl Z

theorem downstreamLinearMatrix_step {M : ℕ} {dims : ℕ → ℕ} (θ : LayerWeights M dims)
    (N : Fin M) (hN : N.1 + 1 < M) :
    downstreamLinearMatrix θ N =
      downstreamLinearMatrix θ ⟨N.1 + 1, hN⟩ * θ ⟨N.1 + 1, hN⟩ := by
  rw [downstreamLinearMatrix_def, downstreamMap_step θ id N hN 1, entrywiseAct_id, Matrix.mul_one]
  exact downstreamMap_id_eq_mul θ ⟨N.1 + 1, hN⟩ (θ ⟨N.1 + 1, hN⟩)

/-- Single-sample upstream representation vector `h_{1:N-1}(x) ∈ ℝ^{d_{N-1}}` before layer `N`. -/
noncomputable def upstreamSample {M : ℕ} {dims : ℕ → ℕ} (θ : LayerWeights M dims)
    (σ : ℝ → ℝ) (N : Fin M) (x : Fin (dims 0) → ℝ) : Fin (dims N.1) → ℝ :=
  fun i ↦ upstreamMap θ σ N (sampleCol x) i 0

theorem upstreamSample_def {M : ℕ} {dims : ℕ → ℕ} (θ : LayerWeights M dims)
    (σ : ℝ → ℝ) (N : Fin M) (x : Fin (dims 0) → ℝ) (i : Fin (dims N.1)) :
    upstreamSample θ σ N x i = upstreamMap θ σ N (sampleCol x) i 0 := by rfl

@[simp, grind =]
theorem upstreamMap_sampleCol {M : ℕ} {dims : ℕ → ℕ} (θ : LayerWeights M dims)
    (σ : ℝ → ℝ) (N : Fin M) (x : Fin (dims 0) → ℝ) :
    upstreamMap θ σ N (sampleCol x) = sampleCol (upstreamSample θ σ N x) := by
  ext i j
  fin_cases j
  simp [sampleCol_apply, upstreamSample_def]

/-- Single-sample layerwise factorization for linear (`σ = id`) networks under perturbation of
layer `N`. -/
theorem evalSample_perturbLayer_id {M : ℕ} [NeZero M] {dims : ℕ → ℕ}
    (θ : LayerWeights M dims) (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ)
    (x : Fin (dims 0) → ℝ) :
    evalSample (perturbLayer θ N ΔW) id x =
      downstreamLinearMatrix θ N *ᵥ ((θ N + ΔW) *ᵥ upstreamSample θ id N x) := by
  ext i
  rw [evalSample_def, evalBatch_perturbLayer, downstreamMap_id_eq_mul, upstreamMap_sampleCol,
    mul_sampleCol, mul_sampleCol, sampleCol_apply]

/-- Single-layer linear-network Margin-Lipschitz robustness bound at layer `N`: if perturbing only
`W_N` by `ΔW` changes the predicted class on `x`, then
`outputMargin θ id x t ht ≤ √2 ‖W_M ⋯ W_{N+1}‖_2 ‖h_{1:N-1}(x)‖_2 ‖ΔW‖_F`. -/
theorem thm_margin_robustness_singleLayer_linear {M : ℕ} [NeZero M] {dims : ℕ → ℕ}
    (θ : LayerWeights M dims) (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ)
    (x : Fin (dims 0) → ℝ) (t : Fin (dims M))
    (ht : (Finset.univ.erase t).Nonempty)
    (hmis : ∃ w ≠ t,
      evalSample (perturbLayer θ N ΔW) id x t ≤ evalSample (perturbLayer θ N ΔW) id x w) :
    open scoped Matrix.Norms.Frobenius in
    outputMargin θ id x t ht ≤
      Real.sqrt 2 *
        (‖(downstreamLinearMatrix θ N).toEuclideanLin.toContinuousLinearMap‖ *
          ‖(WithLp.toLp 2 (upstreamSample θ id N x) : EuclideanSpace ℝ (Fin (dims N.1)))‖) *
        ‖ΔW‖ := by
  open scoped Matrix.Norms.Frobenius in
  let A := downstreamLinearMatrix θ N
  let z := upstreamSample θ id N x
  have hLip := lipschitzWith_singleLayerLinear A z
  have hclean : evalSample θ id x = A *ᵥ (θ N *ᵥ z) := by
    simpa only [perturbLayer_zero, add_zero] using evalSample_perturbLayer_id θ N 0 x
  have hpert : evalSample (perturbLayer θ N ΔW) id x = A *ᵥ ((θ N + ΔW) *ᵥ z) :=
    evalSample_perturbLayer_id θ N ΔW x
  have hnonpos : logitMargin (evalSample (perturbLayer θ N ΔW) id x) t ht ≤ 0 :=
    (logitMargin_nonpos_iff _ t ht).mpr hmis
  have hout := logitMargin_le_sqrt_two_mul_norm_sub
    (evalSample θ id x) (evalSample (perturbLayer θ N ΔW) id x) t ht hnonpos
  have hdist :
      ‖(WithLp.toLp 2 (evalSample (perturbLayer θ N ΔW) id x - evalSample θ id x) :
          EuclideanSpace ℝ (Fin (dims M)))‖ ≤
        (‖A.toEuclideanLin.toContinuousLinearMap‖ *
          ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin (dims N.1)))‖) * ‖ΔW‖ := by
    have hsub : (WithLp.toLp 2 (evalSample (perturbLayer θ N ΔW) id x - evalSample θ id x) :
        EuclideanSpace ℝ (Fin (dims M))) =
        (WithLp.toLp 2 (A *ᵥ ((θ N + ΔW) *ᵥ z)) : EuclideanSpace ℝ (Fin (dims M))) -
          WithLp.toLp 2 (A *ᵥ (θ N *ᵥ z)) := by
      rw [hpert, hclean]
      rfl
    have hW : (θ N + ΔW) - θ N = ΔW := add_sub_cancel_left (θ N) ΔW
    have hlip_bound := hLip.dist_le_mul (θ N + ΔW) (θ N)
    rw [NNReal.coe_mul, coe_nnNorm, coe_nnNorm, dist_eq_norm, dist_eq_norm, hW] at hlip_bound
    rwa [hsub]
  rw [outputMargin_def]
  calc
    logitMargin (evalSample θ id x) t ht ≤
        Real.sqrt 2 *
          ‖(WithLp.toLp 2 (evalSample (perturbLayer θ N ΔW) id x - evalSample θ id x) :
            EuclideanSpace ℝ (Fin (dims M)))‖ := hout
    _ ≤ Real.sqrt 2 *
          ((‖A.toEuclideanLin.toContinuousLinearMap‖ *
            ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin (dims N.1)))‖) * ‖ΔW‖) := by gcongr
    _ = Real.sqrt 2 *
          (‖A.toEuclideanLin.toContinuousLinearMap‖ *
            ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin (dims N.1)))‖) * ‖ΔW‖ := by ring

/-- Downstream product of layerwise spectral norms `∏_{i=N+1}^M ‖W_i‖_2` after layer `N` (equal to
`1` at the final layer `N = M - 1`). -/
noncomputable def downstreamOpNormProd {M : ℕ} {dims : ℕ → ℕ} (θ : LayerWeights M dims)
    (N : Fin M) : ℝ≥0 :=
  ∏ i : {i : Fin M // N.1 < i.1}, ‖(θ i.1).toEuclideanLin.toContinuousLinearMap‖₊

theorem downstreamOpNormProd_def {M : ℕ} {dims : ℕ → ℕ} (θ : LayerWeights M dims)
    (N : Fin M) :
    downstreamOpNormProd θ N =
      ∏ i : {i : Fin M // N.1 < i.1}, ‖(θ i.1).toEuclideanLin.toContinuousLinearMap‖₊ := by rfl

@[simp, grind =]
theorem downstreamOpNormProd_last {M' : ℕ} {dims : ℕ → ℕ} (θ : LayerWeights (M' + 1) dims) :
    downstreamOpNormProd θ (Fin.last M') = 1 := by
  rw [downstreamOpNormProd_def]
  have hempty : (Finset.univ :
      Finset {i : Fin (M' + 1) // (Fin.last M').1 < i.1}) = ∅ := by
    ext ⟨i, hi⟩
    rw [Fin.val_last] at hi
    simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
    exact absurd hi (not_lt_of_ge (Nat.le_of_lt_succ i.2))
  rw [hempty, Finset.prod_empty]

theorem downstreamOpNormProd_step {M : ℕ} {dims : ℕ → ℕ} (θ : LayerWeights M dims)
    (N : Fin M) (hN : N.1 + 1 < M) :
    downstreamOpNormProd θ N =
      ‖(θ ⟨N.1 + 1, hN⟩).toEuclideanLin.toContinuousLinearMap‖₊ *
        downstreamOpNormProd θ ⟨N.1 + 1, hN⟩ := by
  classical
  rw [downstreamOpNormProd_def, downstreamOpNormProd_def]
  let idx : Fin M := ⟨N.1 + 1, hN⟩
  let head : {i : Fin M // N.1 < i.1} := ⟨idx, Nat.lt_succ_self N.1⟩
  let f : {i : Fin M // N.1 < i.1} → ℝ≥0 :=
    fun i ↦ ‖(θ i.1).toEuclideanLin.toContinuousLinearMap‖₊
  have hsplit : (∏ i : {i : Fin M // N.1 < i.1}, f i) =
      f head * ∏ i ∈ Finset.univ \ {head}, f i :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ head)).symm.trans (by
      simp [Finset.erase_eq])
  have hsdiff : (Finset.univ \ {head}) =
      Finset.univ.filter (fun i : {i : Fin M // N.1 < i.1} ↦ idx.1 < i.1.1) := by
    ext i
    constructor
    · intro hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hi
      have hne : i.1 ≠ idx := fun hEq ↦ hi (Subtype.ext hEq)
      have hlt : N.1 < i.1.1 := i.2
      have hvalne : i.1.1 ≠ N.1 + 1 := fun hEq ↦ hne (Fin.ext hEq)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [idx]; omega⟩
    · intro hi
      rw [Finset.mem_filter] at hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_singleton]
      intro hEq
      have hi1 : i.1 = idx := congr_arg Subtype.val hEq
      have hlt : idx.1 < idx.1 := by
        have h2 := hi.2
        rwa [hi1] at h2
      exact lt_irrefl _ hlt
  have hequiv :
      (∏ i ∈ Finset.univ.filter (fun i : {i : Fin M // N.1 < i.1} ↦ idx.1 < i.1.1), f i) =
        ∏ j : {j : Fin M // idx.1 < j.1},
          ‖(θ j.1).toEuclideanLin.toContinuousLinearMap‖₊ := by
    refine Finset.prod_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ hEq; exact Subtype.ext (Subtype.mk.inj hEq)
    · intro j _
      refine ⟨⟨j.1, lt_trans (Nat.lt_succ_self N.1) j.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro _ _; rfl
  rw [hsplit, hsdiff, hequiv]

theorem lipschitzWith_entrywise_oneLipschitz {m : ℕ} {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) :
    LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin m) ↦
      (WithLp.toLp 2 (fun i ↦ σ (v.ofLp i)) : EuclideanSpace ℝ (Fin m))) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [PiLp.sub_apply]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hentry : ‖σ (u.ofLp i) - σ (v.ofLp i)‖ ≤ ‖u.ofLp i - v.ofLp i‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hσ.dist_le_mul (u.ofLp i) (v.ofLp i)
  exact pow_le_pow_left₀ (norm_nonneg _) hentry 2

private theorem lipschitzWith_downstreamMapVec_aux {M' : ℕ} {dims : ℕ → ℕ}
    (θ : LayerWeights (M' + 1) dims) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ)
    (rem k : ℕ) (hk : k < M' + 1) (hrem : M' - k = rem) :
    LipschitzWith (downstreamOpNormProd θ ⟨k, hk⟩)
      (fun v : EuclideanSpace ℝ (Fin (dims (k + 1))) ↦
        (WithLp.toLp 2 (fun i ↦ downstreamMap θ σ ⟨k, hk⟩ (sampleCol v.ofLp) i 0) :
          EuclideanSpace ℝ (Fin (dims (M' + 1))))) := by
  induction rem generalizing k with
  | zero =>
      have hkM : k = M' := by omega
      subst hkM
      have hlast : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
      have haux : ∀ (N : Fin (k + 1)), N = Fin.last k →
          LipschitzWith (downstreamOpNormProd θ N)
            (fun v : EuclideanSpace ℝ (Fin (dims (N.1 + 1))) ↦
              (WithLp.toLp 2 (fun i ↦ downstreamMap θ σ N (sampleCol v.ofLp) i 0) :
                EuclideanSpace ℝ (Fin (dims (k + 1))))) := by
        rintro _ rfl
        rw [downstreamOpNormProd_last]
        apply LipschitzWith.of_dist_le_mul
        intro u v
        rw [NNReal.coe_one, one_mul]
        simp only [downstreamMap_last, sampleCol_apply, WithLp.toLp_ofLp, dist_eq_norm, le_rfl]
      exact haux ⟨k, hk⟩ hlast
  | succ d ih =>
      have hk1 : k + 1 < M' + 1 := by omega
      rw [downstreamOpNormProd_step θ ⟨k, hk⟩ hk1]
      have hih := ih (k + 1) hk1 (by omega)
      have hW_lip :
          LipschitzWith ‖(θ ⟨k + 1, hk1⟩).toEuclideanLin.toContinuousLinearMap‖₊
            (fun v : EuclideanSpace ℝ (Fin (dims (k + 1))) ↦
              (θ ⟨k + 1, hk1⟩).toEuclideanLin.toContinuousLinearMap v) :=
        (θ ⟨k + 1, hk1⟩).toEuclideanLin.toContinuousLinearMap.lipschitzWith
      have hσ_lip := lipschitzWith_entrywise_oneLipschitz (m := dims (k + 1)) hσ
      have hcomp := hih.comp (hW_lip.comp hσ_lip)
      have hfn_eq : ∀ v : EuclideanSpace ℝ (Fin (dims (k + 1))),
          (WithLp.toLp 2 (fun i ↦ downstreamMap θ σ ⟨k, hk⟩ (sampleCol v.ofLp) i 0) :
            EuclideanSpace ℝ (Fin (dims (M' + 1)))) =
          (WithLp.toLp 2 (fun i ↦ downstreamMap θ σ ⟨k + 1, hk1⟩
            (sampleCol ((θ ⟨k + 1, hk1⟩).toEuclideanLin.toContinuousLinearMap
              (WithLp.toLp 2 (fun j ↦ σ (v.ofLp j)))).ofLp) i 0) :
            EuclideanSpace ℝ (Fin (dims (M' + 1)))) := by
        intro v
        ext i
        have hstep := downstreamMap_step θ σ ⟨k, hk⟩ hk1 (sampleCol v.ofLp)
        have hcol : θ ⟨k + 1, hk1⟩ * entrywiseAct σ (sampleCol v.ofLp) =
            sampleCol ((θ ⟨k + 1, hk1⟩).toEuclideanLin.toContinuousLinearMap
              (WithLp.toLp 2 (fun j ↦ σ (v.ofLp j)))).ofLp := by
          rw [entrywiseAct_sampleCol, mul_sampleCol]
          rfl
        change downstreamMap θ σ ⟨k, hk⟩ (sampleCol v.ofLp) i 0 =
          downstreamMap θ σ ⟨k + 1, hk1⟩
            (sampleCol ((θ ⟨k + 1, hk1⟩).toEuclideanLin.toContinuousLinearMap
              (WithLp.toLp 2 (fun j ↦ σ (v.ofLp j)))).ofLp) i 0
        rw [hstep, hcol]
      rw [mul_one] at hcomp
      rw [mul_comm]
      intro u v
      simpa only [Function.comp_def, ← hfn_eq] using hcomp u v

/-- For any `1`-Lipschitz activation `σ`, the downstream map `v ↦ h_{N:M}(sampleCol v)` is
Lipschitz with constant `∏_{i=N+1}^M ‖W_i‖_2` (`downstreamOpNormProd θ N`) in the Euclidean norm. -/
theorem lipschitzWith_downstreamMapVec_of_oneLipschitz {M : ℕ} {dims : ℕ → ℕ}
    (θ : LayerWeights M dims) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (N : Fin M) :
    LipschitzWith (downstreamOpNormProd θ N)
      (fun v : EuclideanSpace ℝ (Fin (dims (N.1 + 1))) ↦
        (WithLp.toLp 2 (fun i ↦ downstreamMap θ σ N (sampleCol v.ofLp) i 0) :
          EuclideanSpace ℝ (Fin (dims M)))) := by
  cases M with
  | zero => exact Fin.elim0 N
  | succ M' =>
      obtain ⟨k, hk⟩ := N
      exact lipschitzWith_downstreamMapVec_aux θ hσ (M' - k) k hk rfl

/-- For any `1`-Lipschitz activation `σ`, the single-layer weight-to-logit map
`W ↦ h_{N:M}(sampleCol (W h_{1:N-1}(x)))` is Frobenius-to-`ℓ_2` Lipschitz with constant
`(∏_{i=N+1}^M ‖W_i‖_2) * ‖h_{1:N-1}(x)‖_2`. -/
theorem lipschitzWith_singleLayerOneLipschitz {M : ℕ} {dims : ℕ → ℕ}
    (θ : LayerWeights M dims) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (N : Fin M)
    (x : Fin (dims 0) → ℝ) :
    open scoped Matrix.Norms.Frobenius in
    LipschitzWith
      (downstreamOpNormProd θ N *
        ‖(WithLp.toLp 2 (upstreamSample θ σ N x) : EuclideanSpace ℝ (Fin (dims N.1)))‖₊)
      (fun W : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ ↦
        (WithLp.toLp 2
          (fun i ↦ downstreamMap θ σ N (sampleCol (W *ᵥ upstreamSample θ σ N x)) i 0) :
          EuclideanSpace ℝ (Fin (dims M)))) := by
  open scoped Matrix.Norms.Frobenius in
  let z := upstreamSample θ σ N x
  have hlin :
      LipschitzWith
        ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin (dims N.1)))‖₊
        (fun W : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ ↦
          (WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℝ (Fin (dims (N.1 + 1))))) := by
    apply LipschitzWith.of_dist_le_mul
    intro W₁ W₂
    rw [coe_nnNorm, dist_eq_norm, dist_eq_norm]
    let zE : EuclideanSpace ℝ (Fin (dims N.1)) := WithLp.toLp 2 z
    have hdiff :
        (WithLp.toLp 2 (W₁ *ᵥ z) : EuclideanSpace ℝ (Fin (dims (N.1 + 1)))) -
          WithLp.toLp 2 (W₂ *ᵥ z) =
        (W₁ - W₂).toEuclideanLin.toContinuousLinearMap zE := by
      ext i
      simp [zE, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hdiff]
    calc
      ‖(W₁ - W₂).toEuclideanLin.toContinuousLinearMap zE‖ ≤
          ‖(W₁ - W₂).toEuclideanLin.toContinuousLinearMap‖ * ‖zE‖ :=
        (W₁ - W₂).toEuclideanLin.toContinuousLinearMap.le_opNorm zE
      _ ≤ ‖W₁ - W₂‖ * ‖zE‖ := by
        gcongr
        exact l2_opNorm_le_frobenius_norm (W₁ - W₂)
      _ = ‖zE‖ * ‖W₁ - W₂‖ := mul_comm _ _
  have hcomp := (lipschitzWith_downstreamMapVec_of_oneLipschitz θ hσ N).comp hlin
  intro W₁ W₂
  exact hcomp W₁ W₂

/-- Repaired Section 6.2 single-layer Margin-Lipschitz robustness bound for general `1`-Lipschitz
activations `σ`: if perturbing only `W_N` by `ΔW` changes the predicted class on `x`, then
`outputMargin θ σ x t ht ≤ √2 * (∏_{i=N+1}^M ‖W_i‖_2 * ‖h_{1:N-1}(x)‖_2) * ‖ΔW‖_F`. -/
theorem thm_margin_robustness_singleLayer_oneLipschitz {M : ℕ} [NeZero M] {dims : ℕ → ℕ}
    (θ : LayerWeights M dims) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ)
    (x : Fin (dims 0) → ℝ) (t : Fin (dims M))
    (ht : (Finset.univ.erase t).Nonempty)
    (hmis : ∃ w ≠ t,
      evalSample (perturbLayer θ N ΔW) σ x t ≤ evalSample (perturbLayer θ N ΔW) σ x w) :
    open scoped Matrix.Norms.Frobenius in
    outputMargin θ σ x t ht ≤
      Real.sqrt 2 *
        ((downstreamOpNormProd θ N : ℝ) *
          ‖(WithLp.toLp 2 (upstreamSample θ σ N x) : EuclideanSpace ℝ (Fin (dims N.1)))‖) *
        ‖ΔW‖ := by
  open scoped Matrix.Norms.Frobenius in
  let z := upstreamSample θ σ N x
  have hLip := lipschitzWith_singleLayerOneLipschitz θ hσ N x
  have heval_eq : ∀ W : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ,
      evalSample (perturbLayer θ N (W - θ N)) σ x =
        fun i ↦ downstreamMap θ σ N (sampleCol (W *ᵥ z)) i 0 := by
    intro W
    ext i
    rw [evalSample_def, evalBatch_perturbLayer, add_sub_cancel, upstreamMap_sampleCol,
      mul_sampleCol]
  have hclean : evalSample θ σ x = fun i ↦ downstreamMap θ σ N (sampleCol (θ N *ᵥ z)) i 0 := by
    simpa only [sub_self, perturbLayer_zero] using heval_eq (θ N)
  have hpert : evalSample (perturbLayer θ N ΔW) σ x =
      fun i ↦ downstreamMap θ σ N (sampleCol ((θ N + ΔW) *ᵥ z)) i 0 := by
    simpa only [add_sub_cancel_left] using heval_eq (θ N + ΔW)
  have hnonpos : logitMargin (evalSample (perturbLayer θ N ΔW) σ x) t ht ≤ 0 :=
    (logitMargin_nonpos_iff _ t ht).mpr hmis
  have hout := logitMargin_le_sqrt_two_mul_norm_sub
    (evalSample θ σ x) (evalSample (perturbLayer θ N ΔW) σ x) t ht hnonpos
  have hdist :
      ‖(WithLp.toLp 2 (evalSample (perturbLayer θ N ΔW) σ x - evalSample θ σ x) :
          EuclideanSpace ℝ (Fin (dims M)))‖ ≤
        ((downstreamOpNormProd θ N : ℝ) *
          ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin (dims N.1)))‖) * ‖ΔW‖ := by
    have hsub : (WithLp.toLp 2 (evalSample (perturbLayer θ N ΔW) σ x - evalSample θ σ x) :
        EuclideanSpace ℝ (Fin (dims M))) =
        (WithLp.toLp 2 (fun i ↦ downstreamMap θ σ N (sampleCol ((θ N + ΔW) *ᵥ z)) i 0) :
            EuclideanSpace ℝ (Fin (dims M))) -
          WithLp.toLp 2 (fun i ↦ downstreamMap θ σ N (sampleCol (θ N *ᵥ z)) i 0) := by
      rw [hpert, hclean]
      rfl
    have hW : (θ N + ΔW) - θ N = ΔW := add_sub_cancel_left (θ N) ΔW
    have hlip_bound := hLip.dist_le_mul (θ N + ΔW) (θ N)
    rw [NNReal.coe_mul, coe_nnNorm, dist_eq_norm, dist_eq_norm, hW] at hlip_bound
    rwa [hsub]
  rw [outputMargin_def]
  calc
    logitMargin (evalSample θ σ x) t ht ≤
        Real.sqrt 2 *
          ‖(WithLp.toLp 2 (evalSample (perturbLayer θ N ΔW) σ x - evalSample θ σ x) :
            EuclideanSpace ℝ (Fin (dims M)))‖ := hout
    _ ≤ Real.sqrt 2 *
          (((downstreamOpNormProd θ N : ℝ) *
            ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin (dims N.1)))‖) * ‖ΔW‖) := by gcongr
    _ = Real.sqrt 2 *
          ((downstreamOpNormProd θ N : ℝ) *
            ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin (dims N.1)))‖) * ‖ΔW‖ := by ring

theorem lipschitzWith_relu : LipschitzWith 1 relu := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, relu_def, relu_def]
  have ha : |max 0 a - max 0 b| ≤ |a - b| := by
    rcases le_total 0 a with ha0 | ha0 <;> rcases le_total 0 b with hb0 | hb0
    · rw [max_eq_right ha0, max_eq_right hb0]
    · rw [max_eq_right ha0, max_eq_left hb0, sub_zero]
      rw [abs_of_nonneg ha0, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha0, max_eq_right hb0, zero_sub, abs_neg]
      rw [abs_of_nonneg hb0, abs_of_nonpos (by linarith), neg_sub]
      linarith
    · rw [max_eq_left ha0, max_eq_left hb0, sub_self, abs_zero]
      exact abs_nonneg _
  exact ha

/-- Compiling 3-layer `relu` counterexample to the Section 6.2 claim
(`experiment_multi.tex:187-190`) that `1`-Lipschitz activations yield the Lipschitz constant
`L_θ = ‖∏_{i=N+1}^M W_i‖_2 ‖h_{1:N-1}(x)‖_2`:
in a 3-layer width-4 `relu` network with `W_3 W_2 = 0` (`θ 2 * θ 1 = 0`), perturbing only `θ 0`
flips the predicted class on `x = (1, 0, 0, 0)ᵀ` from class `0` (positive clean margin `1`,
logits `(1, 0, 0, 0)ᵀ`) to class `1` (perturbed logits `(0, 1, 0, 0)ᵀ`), violating
`outputMargin ≤ √2 ‖θ 2 * θ 1‖_2 ‖x‖_2 ‖ΔW_0‖_F = 0`. -/
theorem thm_margin_robustness_singleLayer_productNorm_counterexample :
    let dims : ℕ → ℕ := fun _ ↦ 4
    let W₀ : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    let W₁ : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 1, 0, 0; -1, -1, 0, 0; 0, 0, 1, 1; 0, 0, -1, -1]
    let W₂ : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 0; 0, 0, 0, 0]
    let θ : LayerWeights 3 dims := Fin.cases W₀ (Fin.cases W₁ (Fin.cases W₂ finZeroElim))
    let ΔW : Matrix (Fin 4) (Fin 4) ℝ :=
      !![-1, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]
    let x : Fin 4 → ℝ := ![1, 0, 0, 0]
    let t : Fin 4 := 0
    let ht : (Finset.univ.erase t).Nonempty := ⟨1, by simp [t]⟩
    LipschitzWith 1 relu ∧
      θ 2 * θ 1 = 0 ∧
      0 < outputMargin θ relu x t ht ∧
      (∃ w ≠ t, evalSample (perturbLayer θ 0 ΔW) relu x t ≤
        evalSample (perturbLayer θ 0 ΔW) relu x w) ∧
      open scoped Matrix.Norms.Frobenius in
      Real.sqrt 2 *
          (‖(θ 2 * θ 1).toEuclideanLin.toContinuousLinearMap‖ *
            ‖(WithLp.toLp 2 (upstreamSample θ relu 0 x) : EuclideanSpace ℝ (Fin 4))‖) *
          ‖ΔW‖ <
        outputMargin θ relu x t ht := by
  intro dims W₀ W₁ W₂ θ ΔW x t ht
  have hθ0 : θ 0 = W₀ := rfl
  have hθ1 : θ 1 = W₁ := rfl
  have hθ2 : θ 2 = W₂ := rfl
  have hprod : θ 2 * θ 1 = 0 := by
    rw [hθ2, hθ1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W₁, W₂, Matrix.mul_apply, Fin.sum_univ_four]
  have heval_eq : ∀ (θ' : LayerWeights 3 dims),
      evalSample θ' relu x = fun i ↦
        (θ' 2 *ᵥ fun j ↦ relu ((θ' 1 *ᵥ fun k ↦ relu ((θ' 0 *ᵥ x) k)) j)) i := by
    intro θ'
    ext i
    rw [evalSample_def, evalBatch_eq_downstream_upstream θ' relu (0 : Fin 3) (sampleCol x)]
    have hu0 : upstreamMap θ' relu (0 : Fin 3) (sampleCol x) = sampleCol x :=
      upstreamMap_zero (by decide : 0 < 3) θ' relu (sampleCol x)
    rw [hu0, downstreamMap_step θ' relu (0 : Fin 3) (by decide)]
    have h1 : (⟨(0 : Fin 3).1 + 1, (by decide : (0 : Fin 3).1 + 1 < 3)⟩ : Fin 3) = 1 := rfl
    rw [h1, downstreamMap_step θ' relu (1 : Fin 3) (by decide)]
    have h2 : (⟨(1 : Fin 3).1 + 1, (by decide : (1 : Fin 3).1 + 1 < 3)⟩ : Fin 3) = Fin.last 2 :=
      rfl
    rw [h2, downstreamMap_last]
    simp only [mul_sampleCol, entrywiseAct_sampleCol, sampleCol_apply]
    rfl
  have hclean_vec : evalSample θ relu x = ![1, 0, 0, 0] := by
    rw [heval_eq θ, hθ0, hθ1, hθ2]
    have h0 : (fun k ↦ relu ((W₀ *ᵥ x) k)) = ![1, 0, 0, 0] := by
      ext i
      fin_cases i <;> simp [W₀, x, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h1 : (fun j ↦ relu ((W₁ *ᵥ ![1, 0, 0, 0]) j)) = ![1, 0, 0, 0] := by
      ext i
      fin_cases i
      · simp [W₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, relu_def, W₁]
        norm_num
      · simp [W₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [W₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h2 : (W₂ *ᵥ ![1, 0, 0, 0]) = ![1, 0, 0, 0] := by
      ext i
      fin_cases i <;> simp [W₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ext i
    change (W₂ *ᵥ fun j ↦ relu ((W₁ *ᵥ fun k ↦ relu ((W₀ *ᵥ x) k)) j)) i =
      (![1, 0, 0, 0] : Fin 4 → ℝ) i
    rw [h0, h1, h2]
  have hmargin_clean : outputMargin θ relu x t ht = 1 := by
    rw [outputMargin_def, hclean_vec, logitMargin_def]
    have hsup_le :
        ((Finset.univ.erase t).sup' ht (fun i ↦ (![1, 0, 0, 0] : Fin 4 → ℝ) i)) ≤ 0 := by
      refine Finset.sup'_le ht _ fun i hi ↦ ?_
      fin_cases i
      · simp [t] at hi
      · norm_num
      · norm_num
      · norm_num
    have hsup_ge :
        (0 : ℝ) ≤ (Finset.univ.erase t).sup' ht (fun i ↦ (![1, 0, 0, 0] : Fin 4 → ℝ) i) :=
      le_trans (by norm_num) (Finset.le_sup' (fun i ↦ (![1, 0, 0, 0] : Fin 4 → ℝ) i)
        (by decide : (1 : Fin 4) ∈ Finset.univ.erase t))
    have hsup : (Finset.univ.erase t).sup' ht (fun i ↦ (![1, 0, 0, 0] : Fin 4 → ℝ) i) = 0 :=
      le_antisymm hsup_le hsup_ge
    change (![1, 0, 0, 0] : Fin 4 → ℝ) t -
      ((Finset.univ.erase t).sup' ht (fun i ↦ (![1, 0, 0, 0] : Fin 4 → ℝ) i)) = 1
    rw [hsup]
    norm_num [t]
  have hpert0 : perturbLayer θ 0 ΔW 0 = W₀ + ΔW := by
    rw [perturbLayer_self, hθ0]
  have hpert1 : perturbLayer θ 0 ΔW 1 = W₁ := by
    rw [perturbLayer_of_ne θ (by decide : (1 : Fin 3) ≠ 0) ΔW, hθ1]
  have hpert2 : perturbLayer θ 0 ΔW 2 = W₂ := by
    rw [perturbLayer_of_ne θ (by decide : (2 : Fin 3) ≠ 0) ΔW, hθ2]
  have hpert_vec : evalSample (perturbLayer θ 0 ΔW) relu x = ![0, 1, 0, 0] := by
    rw [heval_eq (perturbLayer θ 0 ΔW), hpert0, hpert1, hpert2]
    have h0 : (fun k ↦ relu (((W₀ + ΔW) *ᵥ x) k)) = ![0, 0, 1, 0] := by
      ext i
      fin_cases i <;> simp [W₀, ΔW, x, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h1 : (fun j ↦ relu ((W₁ *ᵥ ![0, 0, 1, 0]) j)) = ![0, 0, 1, 0] := by
      ext i
      fin_cases i
      · simp [W₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [W₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [W₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, relu_def, W₁]
        norm_num
    have h2 : (W₂ *ᵥ ![0, 0, 1, 0]) = ![0, 1, 0, 0] := by
      ext i
      fin_cases i <;> simp [W₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ext i
    change (W₂ *ᵥ fun j ↦ relu ((W₁ *ᵥ fun k ↦ relu (((W₀ + ΔW) *ᵥ x) k)) j)) i =
      (![0, 1, 0, 0] : Fin 4 → ℝ) i
    rw [h0, h1, h2]
  have hflip : ∃ w ≠ t, evalSample (perturbLayer θ 0 ΔW) relu x t ≤
      evalSample (perturbLayer θ 0 ΔW) relu x w := by
    refine ⟨1, by decide, ?_⟩
    rw [hpert_vec]
    norm_num [t]
  refine ⟨lipschitzWith_relu, hprod, ?_, hflip, ?_⟩
  · rw [hmargin_clean]; norm_num
  · rw [hprod]
    have hzero : (0 : Matrix (Fin 4) (Fin 4) ℝ).toEuclideanLin.toContinuousLinearMap = 0 := by
      ext v i
      simp [Matrix.toEuclideanLin]
    rw [hzero, norm_zero, zero_mul, mul_zero, zero_mul, hmargin_clean]
    norm_num

/-! ### 5. Restricted Parameter-Space Lipschitz, Jacobians, and Finite Differences -/

section RestrictedJacobian

/-- Orthogonal coordinate projector `P_S : EuclideanSpace ℝ Θ →L[ℝ] EuclideanSpace ℝ Θ` zeroing
all parameter coordinates outside `S`. -/
noncomputable def coordProj {Θ : Type*} [Fintype Θ] (S : Set Θ) [DecidablePred (· ∈ S)] :
    EuclideanSpace ℝ Θ →L[ℝ] EuclideanSpace ℝ Θ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun j ↦ if j ∈ S then v.ofLp j else 0)
      map_add' := fun u v ↦ by
        ext j
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext j
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp }
    1
    (fun v ↦ by
      rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      apply Real.sqrt_le_sqrt
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change ‖if j ∈ S then v.ofLp j else 0‖ ^ 2 ≤ ‖v.ofLp j‖ ^ 2
      split_ifs
      · exact le_rfl
      · simpa using sq_nonneg _)

@[simp, grind =]
theorem coordProj_ofLp_apply {Θ : Type*} [Fintype Θ] (S : Set Θ) [DecidablePred (· ∈ S)]
    (v : EuclideanSpace ℝ Θ) (j : Θ) :
    (coordProj S v).ofLp j = if j ∈ S then v.ofLp j else 0 := by rfl

@[simp]
theorem coordProj_idem {Θ : Type*} [Fintype Θ] (S : Set Θ) [DecidablePred (· ∈ S)]
    (v : EuclideanSpace ℝ Θ) :
    coordProj S (coordProj S v) = coordProj S v := by
  ext j
  simp only [coordProj_ofLp_apply]
  split_ifs <;> rfl

@[simp]
theorem coordProj_comp_self {Θ : Type*} [Fintype Θ] (S : Set Θ) [DecidablePred (· ∈ S)] :
    (coordProj S).comp (coordProj S) = coordProj S := by
  ext v j
  exact congr_fun (congr_arg WithLp.ofLp (coordProj_idem S v)) j

theorem coordProj_eq_self_of_support {Θ : Type*} [Fintype Θ] (S : Set Θ)
    [DecidablePred (· ∈ S)] {v : EuclideanSpace ℝ Θ} (hv : ∀ j ∉ S, v.ofLp j = 0) :
    coordProj S v = v := by
  ext j
  simp only [coordProj_ofLp_apply]
  split_ifs with hj
  · rfl
  · exact (hv j hj).symm

/-- `coordProj S` is norm-nonexpanding (`‖P_S v‖_2 ≤ ‖v‖_2`). -/
theorem norm_coordProj_le {Θ : Type*} [Fintype Θ] (S : Set Θ) [DecidablePred (· ∈ S)]
    (v : EuclideanSpace ℝ Θ) :
    ‖coordProj S v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using (coordProj S).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) v

/-- Diagonal coordinate projection matrix `P_S = E_S E_Sᵀ ∈ ℝ^{T × T}` with `1` on `S` and `0` on
`Sᶜ`. -/
def coordProjMatrix {T : ℕ} (S : Set (Fin T)) [DecidablePred (· ∈ S)] :
    Matrix (Fin T) (Fin T) ℝ :=
  Matrix.diagonal (fun j ↦ if j ∈ S then 1 else 0)

theorem coordProjMatrix_def {T : ℕ} (S : Set (Fin T)) [DecidablePred (· ∈ S)] :
    coordProjMatrix S = Matrix.diagonal (fun j ↦ if j ∈ S then 1 else 0) := by rfl

@[simp, grind =]
theorem coordProjMatrix_apply {T : ℕ} (S : Set (Fin T)) [DecidablePred (· ∈ S)]
    (i j : Fin T) :
    coordProjMatrix S i j = if i = j then (if i ∈ S then 1 else 0) else 0 := by
  simp [coordProjMatrix, Matrix.diagonal_apply]

@[simp]
theorem coordProjMatrix_transpose {T : ℕ} (S : Set (Fin T)) [DecidablePred (· ∈ S)] :
    (coordProjMatrix S)ᵀ = coordProjMatrix S :=
  Matrix.diagonal_transpose _

@[simp]
theorem coordProjMatrix_mul_self {T : ℕ} (S : Set (Fin T)) [DecidablePred (· ∈ S)] :
    coordProjMatrix S * coordProjMatrix S = coordProjMatrix S := by
  rw [coordProjMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext j
  split_ifs <;> simp

/-- `coordProjMatrix S` represents `coordProj S` on `EuclideanSpace ℝ (Fin T)`. -/
theorem toEuclideanLin_coordProjMatrix {T : ℕ} (S : Set (Fin T)) [DecidablePred (· ∈ S)] :
    (coordProjMatrix S).toEuclideanLin.toContinuousLinearMap = coordProj S := by
  ext v i
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    coordProjMatrix_def, Matrix.mulVec_diagonal, coordProj_ofLp_apply]
  split_ifs <;> simp

/-- Right-multiplying a Jacobian matrix `J` by `coordProjMatrix S` corresponds to precomposing its
Euclidean continuous linear operator with `coordProj S`. -/
theorem toEuclideanLin_mul_coordProjMatrix {c T : ℕ} (J : Matrix (Fin c) (Fin T) ℝ)
    (S : Set (Fin T)) [DecidablePred (· ∈ S)] :
    (J * coordProjMatrix S).toEuclideanLin.toContinuousLinearMap =
      J.toEuclideanLin.toContinuousLinearMap.comp (coordProj S) := by
  ext v i
  have hv := congr_arg WithLp.ofLp
    (DFunLike.congr_fun (toEuclideanLin_coordProjMatrix S) v)
  simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply] at hv ⊢
  rw [← Matrix.mulVec_mulVec, hv]

/-- Restricted parameter-space local directional variation supremum
`sup_{‖Δθ‖_2 = 1, supp(Δθ) ⊆ S} ‖f(θ₀ + Δθ) - f(θ₀)‖_2`. -/
noncomputable def restrictedParamLipschitz {Θ : Type*} [Fintype Θ] {c : ℕ}
    (f : EuclideanSpace ℝ Θ → EuclideanSpace ℝ (Fin c))
    (θ₀ : EuclideanSpace ℝ Θ) (S : Set Θ) : ℝ :=
  sSup {r : ℝ | ∃ Δθ : EuclideanSpace ℝ Θ,
    ‖Δθ‖ = 1 ∧ (∀ j ∉ S, Δθ.ofLp j = 0) ∧ r = ‖f (θ₀ + Δθ) - f θ₀‖}

theorem restrictedParamLipschitz_def {Θ : Type*} [Fintype Θ] {c : ℕ}
    (f : EuclideanSpace ℝ Θ → EuclideanSpace ℝ (Fin c))
    (θ₀ : EuclideanSpace ℝ Θ) (S : Set Θ) :
    restrictedParamLipschitz f θ₀ S =
      sSup {r : ℝ | ∃ Δθ : EuclideanSpace ℝ Θ,
        ‖Δθ‖ = 1 ∧ (∀ j ∉ S, Δθ.ofLp j = 0) ∧ r = ‖f (θ₀ + Δθ) - f θ₀‖} := by rfl

/-- On any affine linearization `θ ↦ y₀ + J(θ - θ₀)`, the restricted parameter-space Lipschitz
constant over `S` equals the spectral/operator norm `‖J ∘ P_S‖_2`. -/
theorem restrictedParamLipschitz_affine_eq_opNorm {Θ : Type*} [Fintype Θ] {c : ℕ}
    (y₀ : EuclideanSpace ℝ (Fin c)) (θ₀ : EuclideanSpace ℝ Θ)
    (J : EuclideanSpace ℝ Θ →L[ℝ] EuclideanSpace ℝ (Fin c))
    (S : Set Θ) [DecidablePred (· ∈ S)] :
    restrictedParamLipschitz (fun θ ↦ y₀ + J (θ - θ₀)) θ₀ S = ‖J.comp (coordProj S)‖ := by
  classical
  rw [restrictedParamLipschitz_def]
  let A : Set ℝ := {r : ℝ | ∃ Δθ : EuclideanSpace ℝ Θ,
    ‖Δθ‖ = 1 ∧ (∀ j ∉ S, Δθ.ofLp j = 0) ∧
      r = ‖(y₀ + J ((θ₀ + Δθ) - θ₀)) - (y₀ + J (θ₀ - θ₀))‖}
  change sSup A = ‖J.comp (coordProj S)‖
  have hsimp : ∀ Δθ : EuclideanSpace ℝ Θ,
      ‖(y₀ + J ((θ₀ + Δθ) - θ₀)) - (y₀ + J (θ₀ - θ₀))‖ = ‖J Δθ‖ := by
    intro Δθ
    simp
  by_cases hS : S.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hS
    let e₀ : EuclideanSpace ℝ Θ := PiLp.single 2 j₀ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have he₀_supp : ∀ j ∉ S, e₀.ofLp j = 0 := by
      intro j hj
      have hne : j ≠ j₀ := fun hEq ↦ hj (hEq ▸ hj₀)
      simp [e₀, hne]
    have hA_ne : A.Nonempty := ⟨‖J e₀‖, e₀, he₀_norm, he₀_supp, (hsimp e₀).symm⟩
    have hA_ub : ∀ r ∈ A, r ≤ ‖J.comp (coordProj S)‖ := by
      rintro r ⟨Δθ, hnorm, hsupp, rfl⟩
      rw [hsimp, ← coordProj_eq_self_of_support S hsupp]
      simpa only [ContinuousLinearMap.comp_apply, hnorm, mul_one] using
        (J.comp (coordProj S)).le_opNorm Δθ
    have hle : sSup A ≤ ‖J.comp (coordProj S)‖ := csSup_le hA_ne hA_ub
    have hA_bdd : BddAbove A := ⟨‖J.comp (coordProj S)‖, hA_ub⟩
    have hsSup_nonneg : 0 ≤ sSup A :=
      le_trans (norm_nonneg (J e₀)) (le_csSup hA_bdd ⟨e₀, he₀_norm, he₀_supp, (hsimp e₀).symm⟩)
    have hge : ‖J.comp (coordProj S)‖ ≤ sSup A := by
      refine ContinuousLinearMap.opNorm_le_bound _ hsSup_nonneg fun v ↦ ?_
      let w := coordProj S v
      by_cases hw : w = 0
      · simp only [ContinuousLinearMap.comp_apply]
        rw [show coordProj S v = 0 from hw, map_zero, norm_zero]
        positivity
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let u : EuclideanSpace ℝ Θ := ‖w‖⁻¹ • w
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
            inv_mul_cancel₀ hw_pos.ne']
        have hu_supp : ∀ j ∉ S, u.ofLp j = 0 := by
          intro j hj
          simp [u, w, coordProj_ofLp_apply, hj]
        have hu_mem : ‖J u‖ ∈ A := ⟨u, hu_norm, hu_supp, (hsimp u).symm⟩
        have hJu_le : ‖J u‖ ≤ sSup A := le_csSup hA_bdd hu_mem
        have hw_eq : w = ‖w‖ • u := by
          simp [u, smul_smul, mul_inv_cancel₀ hw_pos.ne']
        calc
          ‖(J.comp (coordProj S)) v‖ = ‖J w‖ := by rfl
          _ = ‖w‖ * ‖J u‖ := by
            conv_lhs => rw [hw_eq]
            rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos]
          _ ≤ ‖v‖ * sSup A := by
            gcongr
            exact norm_coordProj_le S v
          _ = sSup A * ‖v‖ := mul_comm _ _
    exact le_antisymm hle hge
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    have hA_empty : A = ∅ := by
      ext r
      simp only [A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro Δθ hnorm hsupp _
      have hzero : Δθ = 0 := by
        ext j
        exact hsupp j (by simp [hS])
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hcomp_zero : J.comp (coordProj S) = 0 := by
      ext v i
      have hpz : coordProj S v = 0 := by
        ext j
        simp [coordProj_ofLp_apply, hS]
      simp [hpz]
    rw [hA_empty, Real.sSup_empty, hcomp_zero, norm_zero]

/-- The top singular value `σ_max(J)` of a parameter Jacobian matrix `J ∈ ℝ^{c × T}` (`0 < min c T`)
equals its Euclidean spectral norm `‖J‖_2`. -/
theorem jacobian_topSingularValue_eq_opNorm {c T : ℕ} (J : Matrix (Fin c) (Fin T) ℝ)
    (h0 : 0 < min c T) :
    (Matrix.canonicalThinSVD J).s ⟨0, h0⟩ = ‖J.toEuclideanLin.toContinuousLinearMap‖ :=
  (Matrix.isOrderedThinSVD_canonicalThinSVD J).singularValues_zero_eq_l2_opNorm h0

/-- The top singular value `σ_max(J P_S)` of the coordinate-restricted parameter Jacobian matrix
`J * coordProjMatrix S` (`0 < min c T`) equals `‖J P_S‖_2` (and equivalently
`‖J ∘ coordProj S‖_2`). -/
theorem restricted_jacobian_topSingularValue_eq_opNorm {c T : ℕ} (J : Matrix (Fin c) (Fin T) ℝ)
    (S : Set (Fin T)) [DecidablePred (· ∈ S)] (h0 : 0 < min c T) :
    (Matrix.canonicalThinSVD (J * coordProjMatrix S)).s ⟨0, h0⟩ =
        ‖(J * coordProjMatrix S).toEuclideanLin.toContinuousLinearMap‖ ∧
      ‖(J * coordProjMatrix S).toEuclideanLin.toContinuousLinearMap‖ =
        ‖J.toEuclideanLin.toContinuousLinearMap.comp (coordProj S)‖ :=
  ⟨(Matrix.isOrderedThinSVD_canonicalThinSVD
      (J * coordProjMatrix S)).singularValues_zero_eq_l2_opNorm h0,
    congr_arg norm (toEuclideanLin_mul_coordProjMatrix J S)⟩

/-- Restricted parameter-space Fréchet derivative chain rule: if `f` has Fréchet derivative `J` at
`θ₀`, then `v ↦ f (θ₀ + P_S v)` has Fréchet derivative `J ∘ P_S` at `0`. -/
theorem hasFDerivAt_restricted_param {Θ : Type*} [Fintype Θ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ Θ → F}
    {θ₀ : EuclideanSpace ℝ Θ} {J : EuclideanSpace ℝ Θ →L[ℝ] F}
    (hf : HasFDerivAt f J θ₀) (S : Set Θ) [DecidablePred (· ∈ S)] :
    HasFDerivAt (fun v ↦ f (θ₀ + coordProj S v)) (J.comp (coordProj S)) 0 := by
  have hinner : HasFDerivAt (fun v ↦ θ₀ + coordProj S v) (coordProj S) 0 := by
    have hadd := (hasFDerivAt_const θ₀ (0 : EuclideanSpace ℝ Θ)).add (coordProj S).hasFDerivAt
    have hfn : (fun v ↦ θ₀ + coordProj S v) = (fun _ ↦ θ₀) + ⇑(coordProj S) := rfl
    rw [hfn]
    simpa only [zero_add] using hadd
  have hf0 : HasFDerivAt f J (θ₀ + coordProj S 0) := by
    simpa only [map_zero, add_zero] using hf
  exact hf0.comp 0 hinner

/-- Central finite-difference quotient `(f(θ₀ + ε v) - f(θ₀ - ε v)) / (2 ε)` along direction `v`
with step size `ε`. -/
noncomputable def centralFiniteDiff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E → F) (θ₀ v : E) (ε : ℝ) : F :=
  (2 * ε)⁻¹ • (f (θ₀ + ε • v) - f (θ₀ - ε • v))

theorem centralFiniteDiff_def {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E → F) (θ₀ v : E) (ε : ℝ) :
    centralFiniteDiff f θ₀ v ε = (2 * ε)⁻¹ • (f (θ₀ + ε • v) - f (θ₀ - ε • v)) := by rfl

/-- Exactness of central finite differences on affine maps: for any linear map `J : E →ₗ[ℝ] F`,
base offset `y₀ : F`, operating point `θ₀ : E`, direction `v : E`, and nonzero step size `ε ≠ 0`,
the central finite difference of `f(θ) = y₀ + J(θ - θ₀)` equals the exact Jacobian-vector product
`J v`. -/
theorem centralFiniteDiff_affine_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (J : E →ₗ[ℝ] F) (y₀ : F) (θ₀ v : E) {ε : ℝ}
    (hε : ε ≠ 0) :
    (2 * ε)⁻¹ •
      ((y₀ + J ((θ₀ + ε • v) - θ₀)) - (y₀ + J ((θ₀ - ε • v) - θ₀))) = J v := by
  have h2ε : 2 * ε ≠ 0 := mul_ne_zero two_ne_zero hε
  have hsub : (y₀ + J ((θ₀ + ε • v) - θ₀)) - (y₀ + J ((θ₀ - ε • v) - θ₀)) =
      (2 * ε) • J v := by
    rw [add_sub_cancel_left, sub_sub_cancel_left, map_neg, map_smul,
      add_sub_add_left_eq_sub, sub_neg_eq_add, ← add_smul, ← two_mul]
  rw [hsub, smul_smul, inv_mul_cancel₀ h2ε, one_smul]

/-- Central finite-difference exactness via `centralFiniteDiff` along a coordinate-projected
direction `coordProj S v` on affine parameterizations. -/
theorem centralFiniteDiff_restricted_affine_eq {Θ : Type*} [Fintype Θ] {F : Type*}
    [AddCommGroup F] [Module ℝ F] (J : EuclideanSpace ℝ Θ →ₗ[ℝ] F) (y₀ : F)
    (θ₀ v : EuclideanSpace ℝ Θ) (S : Set Θ) [DecidablePred (· ∈ S)] {ε : ℝ} (hε : ε ≠ 0) :
    centralFiniteDiff (fun θ ↦ y₀ + J (θ - θ₀)) θ₀ (coordProj S v) ε = J (coordProj S v) := by
  rw [centralFiniteDiff_def]
  exact centralFiniteDiff_affine_eq J y₀ θ₀ (coordProj S v) hε

end RestrictedJacobian

end Papers.arxiv_2601_16880
