module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjie Tong, Peng Chen, "From Sparse
   Sensors to Continuous Fields: STRIDE for Spatiotemporal Reconstruction", arXiv:2602.04201
   (v1), https://arxiv.org/abs/2602.04201v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04201.Defs
public import PaperLib.Topology.MetricSpace.ProductBoxDimension

/-!
# Continuity, Quantitative Stability, and Minimax Error Floors for Field Reconstruction

Metric-dimension invariance, continuity, quantitative stability, and minimax reconstruction error
floors for the observation-window space $Y = \Phi_k(\mathcal{A})$ and continuous-field
reconstruction operator $T : Y \to C^0(\Omega, \mathbb{R}^{d_x})$ of Yanjie Tong and Peng Chen,
*From Sparse Sensors to Continuous Fields: STRIDE for Spatiotemporal Reconstruction*
(`arXiv:2602.04201v1`):
- bi-Lipschitz equivalence of $\Phi_k$ on $\mathcal{A}$, Lipschitz continuity of $\Psi$ on $Y$,
  compactness of $Y$, and box-dimension equality $\overline{\dim}_{\mathrm{B}}(Y) = d_A$;
- continuity of $T = \iota \circ G_k \circ \Psi$ on compact $Y$ and $C^0$, pointwise, and supremum
  Lipschitz bounds, plus modulus-of-continuity stability (`HasInverseModulusObservability`);
- well-posedness (`Nonempty`, `BddAbove`) of the intrinsic ambiguity $\alpha(\varepsilon)$ and the
  midpoint minimax lower bound $\frac{1}{2} c_{\mathrm{ev}} \alpha(2\delta)$ over
  $\delta$-perturbed observation windows.

## Main declarations

- `Papers.arxiv_2602_04201.StableDelayObservability.biLipschitzOnWith`,
  `Papers.arxiv_2602_04201.StableDelayObservability.lipschitzOnWith_inverse`,
  `Papers.arxiv_2602_04201.StableDelayObservability.continuousOn_inverse`,
  `Papers.arxiv_2602_04201.StableDelayObservability.isCompact_delayWindowSet`,
  `Papers.arxiv_2602_04201.StableDelayObservability.hasFiniteUpperBoxDim_delayWindowSet`,
  `Papers.arxiv_2602_04201.StableDelayObservability.realUpperBoxDim_delayWindowSet`.
- `Papers.arxiv_2602_04201.continuousOn_reconstructOp`,
  `Papers.arxiv_2602_04201.forall_norm_embed_le_iff`,
  `Papers.arxiv_2602_04201.norm_reconstructOp_sub_le`,
  `Papers.arxiv_2602_04201.ciSup_norm_reconstructOp_sub_le`,
  `Papers.arxiv_2602_04201.HasInverseModulusObservability`,
  `Papers.arxiv_2602_04201.norm_reconstructOp_sub_le_of_modulus`,
  `Papers.arxiv_2602_04201.ciSup_norm_reconstructOp_sub_le_of_modulus`.
- `Papers.arxiv_2602_04201.delayAmbiguityValues`, `Papers.arxiv_2602_04201.delayAmbiguity`,
  `Papers.arxiv_2602_04201.midpoint_window_perturbation_and_error_lower_bound`,
  `Papers.arxiv_2602_04201.not_exists_estimator_lt_delayAmbiguity_floor`,
  `Papers.arxiv_2602_04201.delayAmbiguity_floor_le_of_uniform_bound`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2602.04201v1`):
  Section 3.2 (`\label{assump:delay-obs}`, Eqs. (12)--(13)),
  Section 3.3 (Eq. (14); `\label{lem:stability-T}`, Eq. (15)),
  Appendix A.1,
  Remark A.1 (`\label{rem:approx-embedding}`, Eqs. (19)--(21)).

## Formalization Notes

None.
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_04201

variable {Ω : Type*} [TopologicalSpace Ω] {d_μ d_x d_o N_s : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Bi-Lipschitz Delay Observability Consequences and Box-Dimension Invariance -/

section ObservabilityConsequences

variable {ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x))} {sensors : Fin N_s → Ω}
variable {proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o)}
variable {F : EuclideanSpace ℝ (Fin d_μ) → X → X} {k : ℕ} {A : Set (AugmentedState d_μ X)}
variable {Ψ : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → AugmentedState d_μ X}
variable {L_Φ L_Ψ : ℝ}

/-- Under stable delay observability, $\Phi_k$ is $(L_\Psi, L_\Phi)$-bi-Lipschitz on
$\mathcal{A}$. -/
theorem StableDelayObservability.biLipschitzOnWith
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ) :
    BiLipschitzOnWith (Real.toNNReal L_Ψ) (Real.toNNReal L_Φ)
      (forwardDelayMap ι sensors proj F k) A := by
  refine biLipschitzOnWith_iff_dist.mpr fun a ha a' ha' ↦ ?_
  simp only [dist_eq_norm, Real.coe_toNNReal L_Ψ hobs.L_Ψ_pos.le,
    Real.coe_toNNReal L_Φ hobs.L_Φ_pos.le]
  refine ⟨?_, hobs.lipschitz_forward a ha a' ha'⟩
  calc ‖a - a'‖
    _ = ‖Ψ (forwardDelayMap ι sensors proj F k a) -
          Ψ (forwardDelayMap ι sensors proj F k a')‖ := by
        rw [hobs.left_inv a ha, hobs.left_inv a' ha']
    _ ≤ L_Ψ * ‖forwardDelayMap ι sensors proj F k a -
          forwardDelayMap ι sensors proj F k a'‖ :=
        hobs.lipschitz_inverse _ (mem_delayWindowSet_iff.mpr ⟨a, ha, rfl⟩) _
          (mem_delayWindowSet_iff.mpr ⟨a', ha', rfl⟩)

/-- Under stable delay observability, $\Psi$ is $L_\Psi$-Lipschitz on $Y = \Phi_k(\mathcal{A})$. -/
theorem StableDelayObservability.lipschitzOnWith_inverse
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ) :
    LipschitzOnWith (Real.toNNReal L_Ψ) Ψ (delayWindowSet ι sensors proj F k A) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun y hy y' hy' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L_Ψ hobs.L_Ψ_pos.le]
  exact hobs.lipschitz_inverse y hy y' hy'

/-- Under stable delay observability, $\Psi$ is continuous on $Y = \Phi_k(\mathcal{A})$. -/
theorem StableDelayObservability.continuousOn_inverse
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ) :
    ContinuousOn Ψ (delayWindowSet ι sensors proj F k A) :=
  hobs.lipschitzOnWith_inverse.continuousOn

/-- Compactness of $\mathcal{A}$ transfers to $Y = \Phi_k(\mathcal{A})$ under stable delay
observability. -/
theorem StableDelayObservability.isCompact_delayWindowSet
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ) (hA : IsCompact A) :
    IsCompact (delayWindowSet ι sensors proj F k A) := by
  rw [delayWindowSet_def]
  exact hA.image_of_continuousOn hobs.biLipschitzOnWith.continuousOn

/-- Under finite-dimensional complexity of $\mathcal{A}$ and stable delay observability,
$Y = \Phi_k(\mathcal{A})$ has finite upper box-counting dimension. -/
theorem StableDelayObservability.hasFiniteUpperBoxDim_delayWindowSet
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    (hA : HasFiniteDimComplexity A) :
    Metric.HasFiniteUpperBoxDim (delayWindowSet ι sensors proj F k A) := by
  rw [delayWindowSet_def]
  exact hobs.biLipschitzOnWith.hasFiniteUpperBoxDim_image_iff.mpr hA.hasFiniteBoxDim

/-- Bi-Lipschitz delay observability preserves real upper box-counting dimension:
$\overline{\dim}_{\mathrm{B}}(\Phi_k(\mathcal{A})) = \overline{\dim}_{\mathrm{B}}(\mathcal{A})$. -/
theorem StableDelayObservability.realUpperBoxDim_delayWindowSet
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    (hA : HasFiniteDimComplexity A) :
    Metric.realUpperBoxDim (delayWindowSet ι sensors proj F k A) = augmentedBoxDim A := by
  rw [delayWindowSet_def, augmentedBoxDim_def]
  exact hobs.biLipschitzOnWith.realUpperBoxDim_image hA.isCompact.totallyBounded

/-- For compact $\mathcal{A}$, stable delay observability and continuity of $G_k$ on $\mathcal{A}$
imply that $Y = \Phi_k(\mathcal{A})$ is compact and $T = \iota \circ G_k \circ \Psi$ is continuous
on $Y$. -/
theorem continuousOn_reconstructOp
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    (hA : IsCompact A) (hcont : ContinuousOn (endWindowState F k) A) :
    IsCompact (delayWindowSet ι sensors proj F k A) ∧
      ContinuousOn (reconstructOp ι F k Ψ) (delayWindowSet ι sensors proj F k A) := by
  refine ⟨hobs.isCompact_delayWindowSet hA, ?_⟩
  rw [reconstructOp_def]
  exact ι.continuous.comp_continuousOn (hcont.comp hobs.continuousOn_inverse hobs.mapsTo)

end ObservabilityConsequences

/-! ### Modulus-of-Continuity Observability and Quantitative Stability of $T$ -/

section ModulusAndLipschitzStability

/-- Delay observability on $\mathcal{A}$ at lag $k$ with inverse modulus $\omega : \mathbb{R} \to
\mathbb{R}$ controlling $\|\Psi(\boldsymbol{y}) - \Psi(\boldsymbol{y}')\| \le
\omega(\|\boldsymbol{y} - \boldsymbol{y}'\|)$ on $Y = \Phi_k(\mathcal{A})$. -/
structure HasInverseModulusObservability
    (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x))) (sensors : Fin N_s → Ω)
    (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ) (A : Set (AugmentedState d_μ X))
    (Ψ : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → AugmentedState d_μ X)
    (ω : ℝ → ℝ) : Prop where
  /-- Injectivity of the forward delay map $\Phi_k$ on $\mathcal{A}$. -/
  injOn : InjOn (forwardDelayMap ι sensors proj F k) A
  /-- $\Psi$ maps $Y = \Phi_k(\mathcal{A})$ into $\mathcal{A}$. -/
  mapsTo : MapsTo Ψ (delayWindowSet ι sensors proj F k A) A
  /-- Left-inverse identity $\Psi(\Phi_k(\boldsymbol{a})) = \boldsymbol{a}$ on $\mathcal{A}$. -/
  left_inv : ∀ a ∈ A, Ψ (forwardDelayMap ι sensors proj F k a) = a
  /-- Right-inverse identity $\Phi_k(\Psi(\boldsymbol{y})) = \boldsymbol{y}$ on $Y$. -/
  right_inv : ∀ y ∈ delayWindowSet ι sensors proj F k A,
    forwardDelayMap ι sensors proj F k (Ψ y) = y
  /-- Inverse modulus bound $\|\Psi(\boldsymbol{y}) - \Psi(\boldsymbol{y}')\| \le
  \omega(\|\boldsymbol{y} - \boldsymbol{y}'\|)$ on $Y = \Phi_k(\mathcal{A})$. -/
  modulus_inverse :
    ∀ y ∈ delayWindowSet ι sensors proj F k A,
    ∀ y' ∈ delayWindowSet ι sensors proj F k A, ‖Ψ y - Ψ y'‖ ≤ ω ‖y - y'‖

/-- On compact $\Omega$, $\|\iota \boldsymbol{x}\|_{C^0} \le C_{\mathrm{ev}} \|\boldsymbol{x}\|_X$
($C_{\mathrm{ev}} \ge 0$) is equivalent to pointwise control $\|(\iota
\boldsymbol{x})(\boldsymbol{\xi})\| \le C_{\mathrm{ev}} \|\boldsymbol{x}\|_X$ on $\Omega$. -/
theorem forall_norm_embed_le_iff [CompactSpace Ω]
    (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x))) {C_ev : ℝ} (hC_ev : 0 ≤ C_ev) :
    (∀ x : X, ‖ι x‖ ≤ C_ev * ‖x‖) ↔ ∀ x : X, ∀ ξ : Ω, ‖(ι x) ξ‖ ≤ C_ev * ‖x‖ :=
  forall_congr' fun x ↦ ContinuousMap.norm_le _ (mul_nonneg hC_ev (norm_nonneg x))

/-- On compact $\Omega$, the pointwise reconstruction difference norms form a `BddAbove` set. -/
theorem bddAbove_range_norm_reconstructOp_sub [CompactSpace Ω]
    (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → AugmentedState d_μ X)
    (y y' : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o)))) :
    BddAbove (range fun ξ : Ω ↦ ‖reconstructOp ι F k Ψ y ξ - reconstructOp ι F k Ψ y' ξ‖) :=
  ⟨‖reconstructOp ι F k Ψ y - reconstructOp ι F k Ψ y'‖, by
    rintro _ ⟨ξ, rfl⟩
    exact ContinuousMap.norm_coe_le_norm (reconstructOp ι F k Ψ y - reconstructOp ι F k Ψ y') ξ⟩

variable {ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x))} {sensors : Fin N_s → Ω}
variable {proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o)}
variable {F : EuclideanSpace ℝ (Fin d_μ) → X → X} {k : ℕ} {A : Set (AugmentedState d_μ X)}
variable {Ψ : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → AugmentedState d_μ X}
variable {ω : ℝ → ℝ} {L_Φ L_Ψ L_Fk C_ev : ℝ}

/-- Stable delay observability specializes `HasInverseModulusObservability` to $\omega(r) =
L_\Psi r$. -/
theorem StableDelayObservability.hasInverseModulusObservability
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ) :
    HasInverseModulusObservability ι sensors proj F k A Ψ (fun r ↦ L_Ψ * r) :=
  ⟨hobs.injOn, hobs.mapsTo, hobs.left_inv, hobs.right_inv, hobs.lipschitz_inverse⟩

/-- If $\omega(r) \to 0$ as $r \to 0^+$, inverse modulus observability yields uniform continuity
of $\Psi$ on $Y = \Phi_k(\mathcal{A})$. -/
theorem HasInverseModulusObservability.uniformContinuousOn_inverse
    (hmod : HasInverseModulusObservability ι sensors proj F k A Ψ ω)
    (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0)) :
    UniformContinuousOn Ψ (delayWindowSet ι sensors proj F k A) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  rcases Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hω.eventually (Iio_mem_nhds hε))) with ⟨δ, hδ, hδ_lt⟩
  refine ⟨δ, hδ, fun y hy y' hy' hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  exact (hmod.modulus_inverse y hy y' hy').trans_lt
    (hδ_lt (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hdist) (norm_nonneg _))

/-- Quantitative $C^0$ stability $\|T(\boldsymbol{y}) - T(\boldsymbol{y}')\|_{C^0} \le
C_{\mathrm{ev}} L_{F^k} \omega(\|\boldsymbol{y} - \boldsymbol{y}'\|)$ under an inverse modulus
$\omega$. -/
theorem norm_reconstructOp_sub_le_of_modulus [CompactSpace Ω]
    (hmod : HasInverseModulusObservability ι sensors proj F k A Ψ ω)
    (hL_Fk : 0 ≤ L_Fk) (hC_ev : 0 ≤ C_ev)
    (hlipG : ∀ a ∈ A, ∀ a' ∈ A, ‖endWindowState F k a - endWindowState F k a'‖ ≤ L_Fk * ‖a - a'‖)
    (hev : ∀ x : X, ∀ ξ : Ω, ‖(ι x) ξ‖ ≤ C_ev * ‖x‖)
    {y y' : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o)))}
    (hy : y ∈ delayWindowSet ι sensors proj F k A)
    (hy' : y' ∈ delayWindowSet ι sensors proj F k A) :
    ‖reconstructOp ι F k Ψ y - reconstructOp ι F k Ψ y'‖ ≤ C_ev * L_Fk * ω ‖y - y'‖ := by
  have hev_norm : ∀ x : X, ‖ι x‖ ≤ C_ev * ‖x‖ := (forall_norm_embed_le_iff ι hC_ev).mpr hev
  rw [reconstructOp_def]; dsimp only; rw [← map_sub]
  calc ‖ι (endWindowState F k (Ψ y) - endWindowState F k (Ψ y'))‖
    _ ≤ C_ev * ‖endWindowState F k (Ψ y) - endWindowState F k (Ψ y')‖ := hev_norm _
    _ ≤ C_ev * (L_Fk * ‖Ψ y - Ψ y'‖) :=
        mul_le_mul_of_nonneg_left (hlipG _ (hmod.mapsTo hy) _ (hmod.mapsTo hy')) hC_ev
    _ ≤ C_ev * (L_Fk * ω ‖y - y'‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hmod.modulus_inverse y hy y' hy') hL_Fk) hC_ev
    _ = C_ev * L_Fk * ω ‖y - y'‖ := (mul_assoc C_ev L_Fk (ω ‖y - y'‖)).symm

/-- Supremum reconstruction stability $\sup_{\boldsymbol{\xi} \in \Omega}
\|T(\boldsymbol{y})(\boldsymbol{\xi}) - T(\boldsymbol{y}')(\boldsymbol{\xi})\| \le
C_{\mathrm{ev}} L_{F^k} \omega(\|\boldsymbol{y} - \boldsymbol{y}'\|)$ on nonempty compact
$\Omega$. -/
theorem ciSup_norm_reconstructOp_sub_le_of_modulus [CompactSpace Ω] [Nonempty Ω]
    (hmod : HasInverseModulusObservability ι sensors proj F k A Ψ ω)
    (hL_Fk : 0 ≤ L_Fk) (hC_ev : 0 ≤ C_ev)
    (hlipG : ∀ a ∈ A, ∀ a' ∈ A, ‖endWindowState F k a - endWindowState F k a'‖ ≤ L_Fk * ‖a - a'‖)
    (hev : ∀ x : X, ∀ ξ : Ω, ‖(ι x) ξ‖ ≤ C_ev * ‖x‖)
    {y y' : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o)))}
    (hy : y ∈ delayWindowSet ι sensors proj F k A)
    (hy' : y' ∈ delayWindowSet ι sensors proj F k A) :
    (⨆ ξ : Ω, ‖reconstructOp ι F k Ψ y ξ - reconstructOp ι F k Ψ y' ξ‖) ≤
      C_ev * L_Fk * ω ‖y - y'‖ :=
  ciSup_le fun ξ ↦
    (ContinuousMap.norm_coe_le_norm (reconstructOp ι F k Ψ y - reconstructOp ι F k Ψ y') ξ).trans
      (norm_reconstructOp_sub_le_of_modulus hmod hL_Fk hC_ev hlipG hev hy hy')

/-- Quantitative $C^0(\Omega, \mathbb{R}^{d_x})$ stability $\|T(\boldsymbol{y}) -
T(\boldsymbol{y}')\|_{C^0} \le C_{\mathrm{ev}} L_{F^k} L_\Psi \|\boldsymbol{y} - \boldsymbol{y}'\|$
under the pointwise evaluation bound $\|(\iota \boldsymbol{x})(\boldsymbol{\xi})\| \le
C_{\mathrm{ev}} \|\boldsymbol{x}\|_X$. -/
theorem norm_reconstructOp_sub_le [CompactSpace Ω]
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    (hL_Fk : 0 ≤ L_Fk) (hC_ev : 0 ≤ C_ev)
    (hlipG : ∀ a ∈ A, ∀ a' ∈ A, ‖endWindowState F k a - endWindowState F k a'‖ ≤ L_Fk * ‖a - a'‖)
    (hev : ∀ x : X, ∀ ξ : Ω, ‖(ι x) ξ‖ ≤ C_ev * ‖x‖)
    {y y' : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o)))}
    (hy : y ∈ delayWindowSet ι sensors proj F k A)
    (hy' : y' ∈ delayWindowSet ι sensors proj F k A) :
    ‖reconstructOp ι F k Ψ y - reconstructOp ι F k Ψ y'‖ ≤ C_ev * L_Fk * L_Ψ * ‖y - y'‖ := by
  simpa only [mul_assoc] using
    norm_reconstructOp_sub_le_of_modulus hobs.hasInverseModulusObservability hL_Fk hC_ev hlipG hev
      hy hy'

/-- Quantitative $C^0(\Omega, \mathbb{R}^{d_x})$ stability under the $C^0$ norm embedding bound
$\|\iota \boldsymbol{x}\|_{C^0} \le C_{\mathrm{ev}} \|\boldsymbol{x}\|_X$. -/
theorem norm_reconstructOp_sub_le_of_norm_bound [CompactSpace Ω]
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    (hL_Fk : 0 ≤ L_Fk) (hC_ev : 0 ≤ C_ev)
    (hlipG : ∀ a ∈ A, ∀ a' ∈ A, ‖endWindowState F k a - endWindowState F k a'‖ ≤ L_Fk * ‖a - a'‖)
    (hev : ∀ x : X, ‖ι x‖ ≤ C_ev * ‖x‖)
    {y y' : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o)))}
    (hy : y ∈ delayWindowSet ι sensors proj F k A)
    (hy' : y' ∈ delayWindowSet ι sensors proj F k A) :
    ‖reconstructOp ι F k Ψ y - reconstructOp ι F k Ψ y'‖ ≤ C_ev * L_Fk * L_Ψ * ‖y - y'‖ :=
  norm_reconstructOp_sub_le hobs hL_Fk hC_ev hlipG ((forall_norm_embed_le_iff ι hC_ev).mp hev) hy
    hy'

/-- Pointwise spatial stability $\|T(\boldsymbol{y})(\boldsymbol{\xi}) -
T(\boldsymbol{y}')(\boldsymbol{\xi})\| \le C_{\mathrm{ev}} L_{F^k} L_\Psi \|\boldsymbol{y} -
\boldsymbol{y}'\|$ on $\Omega$. -/
theorem norm_reconstructOp_apply_sub_le [CompactSpace Ω]
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    (hL_Fk : 0 ≤ L_Fk) (hC_ev : 0 ≤ C_ev)
    (hlipG : ∀ a ∈ A, ∀ a' ∈ A, ‖endWindowState F k a - endWindowState F k a'‖ ≤ L_Fk * ‖a - a'‖)
    (hev : ∀ x : X, ∀ ξ : Ω, ‖(ι x) ξ‖ ≤ C_ev * ‖x‖)
    {y y' : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o)))}
    (hy : y ∈ delayWindowSet ι sensors proj F k A)
    (hy' : y' ∈ delayWindowSet ι sensors proj F k A) (ξ : Ω) :
    ‖reconstructOp ι F k Ψ y ξ - reconstructOp ι F k Ψ y' ξ‖ ≤ C_ev * L_Fk * L_Ψ * ‖y - y'‖ :=
  (ContinuousMap.norm_coe_le_norm (reconstructOp ι F k Ψ y - reconstructOp ι F k Ψ y') ξ).trans
    (norm_reconstructOp_sub_le hobs hL_Fk hC_ev hlipG hev hy hy')

/-- Supremum quantitative stability $\sup_{\boldsymbol{\xi} \in \Omega}
\|T(\boldsymbol{y})(\boldsymbol{\xi}) - T(\boldsymbol{y}')(\boldsymbol{\xi})\| \le
C_{\mathrm{ev}} L_{F^k} L_\Psi \|\boldsymbol{y} - \boldsymbol{y}'\|$ on nonempty compact
$\Omega$. -/
theorem ciSup_norm_reconstructOp_sub_le [CompactSpace Ω] [Nonempty Ω]
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    (hL_Fk : 0 ≤ L_Fk) (hC_ev : 0 ≤ C_ev)
    (hlipG : ∀ a ∈ A, ∀ a' ∈ A, ‖endWindowState F k a - endWindowState F k a'‖ ≤ L_Fk * ‖a - a'‖)
    (hev : ∀ x : X, ∀ ξ : Ω, ‖(ι x) ξ‖ ≤ C_ev * ‖x‖)
    {y y' : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o)))}
    (hy : y ∈ delayWindowSet ι sensors proj F k A)
    (hy' : y' ∈ delayWindowSet ι sensors proj F k A) :
    (⨆ ξ : Ω, ‖reconstructOp ι F k Ψ y ξ - reconstructOp ι F k Ψ y' ξ‖) ≤
      C_ev * L_Fk * L_Ψ * ‖y - y'‖ :=
  ciSup_le fun ξ ↦ norm_reconstructOp_apply_sub_le hobs hL_Fk hC_ev hlipG hev hy hy' ξ

end ModulusAndLipschitzStability

/-! ### Intrinsic Delay Ambiguity Function and Minimax Reconstruction Error Floor -/

section IntrinsicAmbiguity

/-- End-of-window state discrepancies $\|G_k(\boldsymbol{a}) - G_k(\boldsymbol{a}')\|_X$ attained
by pairs $\boldsymbol{a}, \boldsymbol{a}' \in \mathcal{A}$ with delay windows at distance at most
$\varepsilon$. -/
def delayAmbiguityValues (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω) (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (A : Set (AugmentedState d_μ X)) (ε : ℝ) : Set ℝ :=
  {r : ℝ | ∃ a ∈ A, ∃ a' ∈ A,
    ‖forwardDelayMap ι sensors proj F k a - forwardDelayMap ι sensors proj F k a'‖ ≤ ε ∧
      r = ‖endWindowState F k a - endWindowState F k a'‖}

lemma delayAmbiguityValues_def (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω) (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (A : Set (AugmentedState d_μ X)) (ε : ℝ) :
    delayAmbiguityValues ι sensors proj F k A ε =
      {r : ℝ | ∃ a ∈ A, ∃ a' ∈ A,
        ‖forwardDelayMap ι sensors proj F k a - forwardDelayMap ι sensors proj F k a'‖ ≤ ε ∧
          r = ‖endWindowState F k a - endWindowState F k a'‖} := by rfl

/-- The intrinsic delay ambiguity function $\alpha(\varepsilon)$ defined as the supremum of
`delayAmbiguityValues` at window tolerance $\varepsilon$. -/
noncomputable def delayAmbiguity (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω) (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (A : Set (AugmentedState d_μ X)) (ε : ℝ) : ℝ :=
  sSup (delayAmbiguityValues ι sensors proj F k A ε)

lemma delayAmbiguity_def (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω) (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (A : Set (AugmentedState d_μ X)) (ε : ℝ) :
    delayAmbiguity ι sensors proj F k A ε =
      sSup (delayAmbiguityValues ι sensors proj F k A ε) := by rfl

variable {ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x))} {sensors : Fin N_s → Ω}
variable {proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o)}
variable {F : EuclideanSpace ℝ (Fin d_μ) → X → X} {k : ℕ} {A : Set (AugmentedState d_μ X)}
variable {Ψ : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → AugmentedState d_μ X}

@[simp, grind =]
lemma mem_delayAmbiguityValues_iff {ε r : ℝ} :
    r ∈ delayAmbiguityValues ι sensors proj F k A ε ↔
      ∃ a ∈ A, ∃ a' ∈ A,
        ‖forwardDelayMap ι sensors proj F k a - forwardDelayMap ι sensors proj F k a'‖ ≤ ε ∧
          r = ‖endWindowState F k a - endWindowState F k a'‖ := by rfl

private lemma zero_mem_delayAmbiguityValues {ε : ℝ} (hA_ne : A.Nonempty) (hε : 0 ≤ ε) :
    (0 : ℝ) ∈ delayAmbiguityValues ι sensors proj F k A ε := by
  rcases hA_ne with ⟨a, ha⟩
  exact ⟨a, ha, a, ha, by simp [hε], by simp⟩

/-- `delayAmbiguityValues` is nonempty whenever $\mathcal{A}$ is nonempty and $\varepsilon \ge
0$. -/
theorem delayAmbiguityValues_nonempty {ε : ℝ} (hA_ne : A.Nonempty) (hε : 0 ≤ ε) :
    (delayAmbiguityValues ι sensors proj F k A ε).Nonempty :=
  ⟨0, zero_mem_delayAmbiguityValues hA_ne hε⟩

/-- `delayAmbiguityValues` is bounded above when $\mathcal{A}$ is compact and $G_k$ is continuous
on $\mathcal{A}$. -/
theorem bddAbove_delayAmbiguityValues {ε : ℝ}
    (hA : IsCompact A) (hcont : ContinuousOn (endWindowState F k) A) :
    BddAbove (delayAmbiguityValues ι sensors proj F k A ε) := by
  rcases Metric.isBounded_iff.mp (hA.image_of_continuousOn hcont).isBounded with ⟨C, hC⟩
  exact ⟨C, by rintro r ⟨a, ha, a', ha', -, rfl⟩
               simpa only [dist_eq_norm] using hC (mem_image_of_mem _ ha) (mem_image_of_mem _ ha')⟩

/-- Every $\varepsilon$-close delay-window pair in $\mathcal{A}$ has end-of-window state distance
at most $\alpha(\varepsilon)$. -/
theorem le_delayAmbiguity {ε : ℝ} (hA : IsCompact A) (hcont : ContinuousOn (endWindowState F k) A)
    {a a' : AugmentedState d_μ X} (ha : a ∈ A) (ha' : a' ∈ A)
    (hΦ : ‖forwardDelayMap ι sensors proj F k a - forwardDelayMap ι sensors proj F k a'‖ ≤ ε) :
    ‖endWindowState F k a - endWindowState F k a'‖ ≤ delayAmbiguity ι sensors proj F k A ε :=
  le_csSup (bddAbove_delayAmbiguityValues hA hcont) ⟨a, ha, a', ha', hΦ, rfl⟩

/-- Nonnegativity $\alpha(\varepsilon) \ge 0$ for nonempty compact $\mathcal{A}$, continuous $G_k$,
and $\varepsilon \ge 0$. -/
theorem delayAmbiguity_nonneg {ε : ℝ} (hA_ne : A.Nonempty) (hε : 0 ≤ ε)
    (hA : IsCompact A) (hcont : ContinuousOn (endWindowState F k) A) :
    0 ≤ delayAmbiguity ι sensors proj F k A ε :=
  le_csSup (bddAbove_delayAmbiguityValues hA hcont) (zero_mem_delayAmbiguityValues hA_ne hε)

/-- Monotonicity of $\alpha(\varepsilon)$ for $0 \le \varepsilon_1 \le \varepsilon_2$ on nonempty
compact $\mathcal{A}$ with continuous $G_k$. -/
theorem delayAmbiguity_mono {ε₁ ε₂ : ℝ} (hA_ne : A.Nonempty) (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂)
    (hA : IsCompact A) (hcont : ContinuousOn (endWindowState F k) A) :
    delayAmbiguity ι sensors proj F k A ε₁ ≤ delayAmbiguity ι sensors proj F k A ε₂ :=
  csSup_le_csSup (bddAbove_delayAmbiguityValues hA hcont)
    (delayAmbiguityValues_nonempty hA_ne hε₁)
    fun _ ⟨a, ha, a', ha', hle, hr⟩ ↦ ⟨a, ha, a', ha', hle.trans hε, hr⟩

/-- Under stable delay observability and $L_{F^k}$-Lipschitz $G_k$ on nonempty $\mathcal{A}$,
$\alpha(\varepsilon) \le L_{F^k} L_\Psi \varepsilon$ for all $\varepsilon \ge 0$. -/
theorem delayAmbiguity_le_of_stableDelayObservability {L_Φ L_Ψ L_Fk ε : ℝ}
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    (hA_ne : A.Nonempty) (hε : 0 ≤ ε) (hL_Fk : 0 ≤ L_Fk)
    (hlipG : ∀ a ∈ A, ∀ a' ∈ A, ‖endWindowState F k a - endWindowState F k a'‖ ≤ L_Fk * ‖a - a'‖) :
    delayAmbiguity ι sensors proj F k A ε ≤ L_Fk * L_Ψ * ε := by
  rw [delayAmbiguity_def]
  refine csSup_le (delayAmbiguityValues_nonempty hA_ne hε) ?_
  rintro r ⟨a, ha, a', ha', hΦ, rfl⟩
  have hy : forwardDelayMap ι sensors proj F k a ∈ delayWindowSet ι sensors proj F k A :=
    mem_delayWindowSet_iff.mpr ⟨a, ha, rfl⟩
  have hy' : forwardDelayMap ι sensors proj F k a' ∈ delayWindowSet ι sensors proj F k A :=
    mem_delayWindowSet_iff.mpr ⟨a', ha', rfl⟩
  calc ‖endWindowState F k a - endWindowState F k a'‖
    _ ≤ L_Fk * ‖a - a'‖ := hlipG a ha a' ha'
    _ = L_Fk * ‖Ψ (forwardDelayMap ι sensors proj F k a) -
          Ψ (forwardDelayMap ι sensors proj F k a')‖ := by
        rw [hobs.left_inv a ha, hobs.left_inv a' ha']
    _ ≤ L_Fk * (L_Ψ * ‖forwardDelayMap ι sensors proj F k a -
          forwardDelayMap ι sensors proj F k a'‖) :=
        mul_le_mul_of_nonneg_left (hobs.lipschitz_inverse _ hy _ hy') hL_Fk
    _ ≤ L_Fk * (L_Ψ * ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΦ hobs.L_Ψ_pos.le) hL_Fk
    _ = L_Fk * L_Ψ * ε := (mul_assoc L_Fk L_Ψ ε).symm

/-- Injectivity of $\Phi_k$ on nonempty $\mathcal{A}$ implies $\alpha(0) = 0$. -/
theorem delayAmbiguity_zero_of_injOn
    (hA_ne : A.Nonempty) (hinj : InjOn (forwardDelayMap ι sensors proj F k) A) :
    delayAmbiguity ι sensors proj F k A 0 = 0 := by
  have hset : delayAmbiguityValues ι sensors proj F k A 0 = {0} := by
    refine Subset.antisymm ?_
      (singleton_subset_iff.mpr (zero_mem_delayAmbiguityValues hA_ne le_rfl))
    rintro r ⟨a, ha, a', ha', hΦ, rfl⟩
    simp [hinj ha ha' (sub_eq_zero.mp (norm_le_zero_iff.mp hΦ))]
  rw [delayAmbiguity_def, hset, csSup_singleton]

/-- Under stable delay observability on nonempty $\mathcal{A}$, $\alpha(0) = 0$. -/
theorem StableDelayObservability.delayAmbiguity_zero {L_Φ L_Ψ : ℝ}
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ) (hA_ne : A.Nonempty) :
    delayAmbiguity ι sensors proj F k A 0 = 0 :=
  delayAmbiguity_zero_of_injOn hA_ne hobs.injOn

/-- Positivity $\alpha(\varepsilon) > 0$ holds iff two distinct augmented states in $\mathcal{A}$
generate $\varepsilon$-close delay windows with distinct end-of-window states. -/
theorem delayAmbiguity_pos_iff {ε : ℝ} (hA_ne : A.Nonempty) (hε : 0 ≤ ε)
    (hA : IsCompact A) (hcont : ContinuousOn (endWindowState F k) A) :
    0 < delayAmbiguity ι sensors proj F k A ε ↔
      ∃ a ∈ A, ∃ a' ∈ A, a ≠ a' ∧
        ‖forwardDelayMap ι sensors proj F k a - forwardDelayMap ι sensors proj F k a'‖ ≤ ε ∧
        0 < ‖endWindowState F k a - endWindowState F k a'‖ := by
  rw [delayAmbiguity_def,
    lt_csSup_iff (bddAbove_delayAmbiguityValues hA hcont) (delayAmbiguityValues_nonempty hA_ne hε)]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, a', ha', hΦ, rfl⟩, hpos⟩
    exact ⟨a, ha, a', ha', fun h ↦ by simp [h] at hpos, hΦ, hpos⟩
  · rintro ⟨a, ha, a', ha', -, hΦ, hpos⟩
    exact ⟨_, ⟨a, ha, a', ha', hΦ, rfl⟩, hpos⟩

end IntrinsicAmbiguity

section MinimaxErrorFloor

private lemma norm_midpoint_sub_left_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {y y' : V} {δ : ℝ} (h : ‖y - y'‖ ≤ 2 * δ) :
    ‖(2⁻¹ : ℝ) • (y + y') - y‖ ≤ δ := by
  have h12 : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  have hsub : (2⁻¹ : ℝ) • (y + y') - y = (2⁻¹ : ℝ) • (y' - y) := by
    calc (2⁻¹ : ℝ) • (y + y') - y
      _ = (2⁻¹ : ℝ) • (y + y') - (2⁻¹ + 2⁻¹ : ℝ) • y := by rw [h12, one_smul]
      _ = (2⁻¹ : ℝ) • (y' - y) := by rw [smul_add, add_smul, smul_sub]; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
  linarith

variable [CompactSpace Ω]
variable {ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x))} {sensors : Fin N_s → Ω}
variable {proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o)}
variable {F : EuclideanSpace ℝ (Fin d_μ) → X → X} {k : ℕ} {A : Set (AugmentedState d_μ X)}

/-- For any $\boldsymbol{a}, \boldsymbol{a}' \in \mathcal{A}$ with $\|\Phi_k(\boldsymbol{a}) -
\Phi_k(\boldsymbol{a}')\| \le 2\delta$ and any window-only map $\hat{T}$, the midpoint window
$\boldsymbol{y}_{\mathrm{mid}} := \frac{1}{2}(\Phi_k(\boldsymbol{a}) + \Phi_k(\boldsymbol{a}'))$
lies within $\delta$ of both windows and incurs maximum $C^0$ error at least
$\frac{1}{2}\|\iota(G_k(\boldsymbol{a})) - \iota(G_k(\boldsymbol{a}'))\|_{C^0}$. -/
theorem midpoint_window_perturbation_and_error_lower_bound {a a' : AugmentedState d_μ X} {δ : ℝ}
    (hΦ : ‖forwardDelayMap ι sensors proj F k a -
        forwardDelayMap ι sensors proj F k a'‖ ≤ 2 * δ)
    (T_hat : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) →
      C(Ω, EuclideanSpace ℝ (Fin d_x))) :
    let y_mid := (2⁻¹ : ℝ) •
      (forwardDelayMap ι sensors proj F k a + forwardDelayMap ι sensors proj F k a')
    ‖y_mid - forwardDelayMap ι sensors proj F k a‖ ≤ δ ∧
      ‖y_mid - forwardDelayMap ι sensors proj F k a'‖ ≤ δ ∧
      (1 / 2 : ℝ) * ‖ι (endWindowState F k a) - ι (endWindowState F k a')‖ ≤
        max ‖T_hat y_mid - ι (endWindowState F k a)‖
          ‖T_hat y_mid - ι (endWindowState F k a')‖ := by
  intro y_mid
  have h2 : ‖y_mid - forwardDelayMap ι sensors proj F k a'‖ ≤ δ := by
    have hcomm : y_mid = (2⁻¹ : ℝ) •
        (forwardDelayMap ι sensors proj F k a' + forwardDelayMap ι sensors proj F k a) := by
      dsimp only [y_mid]; rw [add_comm (forwardDelayMap ι sensors proj F k a)]
    rw [hcomm]
    exact norm_midpoint_sub_left_le ((norm_sub_rev _ _).trans_le hΦ)
  refine ⟨norm_midpoint_sub_left_le hΦ, h2, ?_⟩
  set u := ι (endWindowState F k a); set u' := ι (endWindowState F k a')
  have htri : ‖u - u'‖ ≤ ‖T_hat y_mid - u‖ + ‖T_hat y_mid - u'‖ := by
    calc ‖u - u'‖ = ‖(u - T_hat y_mid) + (T_hat y_mid - u')‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖u - T_hat y_mid‖ + ‖T_hat y_mid - u'‖ := norm_add_le _ _
      _ = ‖T_hat y_mid - u‖ + ‖T_hat y_mid - u'‖ := by rw [norm_sub_rev u (T_hat y_mid)]
  linarith [le_max_left ‖T_hat y_mid - u‖ ‖T_hat y_mid - u'‖,
    le_max_right ‖T_hat y_mid - u‖ ‖T_hat y_mid - u'‖]

/-- Minimax window-only reconstruction error floor: any uniform $C^0$ bound $B$ over
$\delta$-perturbed windows on $\mathcal{A}$ satisfies $\frac{1}{2} c_{\mathrm{ev}} \alpha(2\delta)
\le B$. -/
theorem delayAmbiguity_floor_le_of_uniform_bound {δ c_ev B : ℝ}
    (hA_ne : A.Nonempty) (hA : IsCompact A) (hcont : ContinuousOn (endWindowState F k) A)
    (hδ : 0 ≤ δ) (hc_ev : 0 < c_ev) (hlow : ∀ x : X, c_ev * ‖x‖ ≤ ‖ι x‖)
    {T_hat : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) →
      C(Ω, EuclideanSpace ℝ (Fin d_x))}
    (herr : ∀ a ∈ A, ∀ y : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))),
      ‖y - forwardDelayMap ι sensors proj F k a‖ ≤ δ →
        ‖T_hat y - ι (endWindowState F k a)‖ ≤ B) :
    (1 / 2 : ℝ) * c_ev * delayAmbiguity ι sensors proj F k A (2 * δ) ≤ B := by
  by_contra! hB
  have hc2 : 0 < (1 / 2 : ℝ) * c_ev := by positivity
  have hdiv : B / ((1 / 2 : ℝ) * c_ev) < delayAmbiguity ι sensors proj F k A (2 * δ) :=
    (div_lt_iff₀ hc2).mpr (by linarith)
  rw [delayAmbiguity_def, lt_csSup_iff (bddAbove_delayAmbiguityValues hA hcont)
    (delayAmbiguityValues_nonempty hA_ne (mul_nonneg zero_le_two hδ))] at hdiv
  rcases hdiv with ⟨r, ⟨a, ha, a', ha', hΦ, rfl⟩, hr⟩
  rcases midpoint_window_perturbation_and_error_lower_bound hΦ T_hat with ⟨hmid_a, hmid_a', hmax⟩
  set y_mid := (2⁻¹ : ℝ) •
    (forwardDelayMap ι sensors proj F k a + forwardDelayMap ι sensors proj F k a')
  have hmul := (div_lt_iff₀ hc2).mp hr
  have hlow_sub : c_ev * ‖endWindowState F k a - endWindowState F k a'‖ ≤
      ‖ι (endWindowState F k a) - ι (endWindowState F k a')‖ := by
    rw [← map_sub]; exact hlow _
  have hlt : B < max ‖T_hat y_mid - ι (endWindowState F k a)‖
      ‖T_hat y_mid - ι (endWindowState F k a')‖ :=
    calc B < (1 / 2 : ℝ) * (c_ev * ‖endWindowState F k a - endWindowState F k a'‖) := by linarith
      _ ≤ (1 / 2 : ℝ) * ‖ι (endWindowState F k a) - ι (endWindowState F k a')‖ :=
          mul_le_mul_of_nonneg_left hlow_sub (by positivity)
      _ ≤ _ := hmax
  exact hlt.not_ge (max_le (herr a ha y_mid hmid_a) (herr a' ha' y_mid hmid_a'))

/-- Minimax window-only reconstruction impossibility theorem: no window-only estimator $\hat{T}$
achieves a uniform $C^0$ error bound $B < \frac{1}{2} c_{\mathrm{ev}} \alpha(2\delta)$ over
$\delta$-perturbed observation windows on $\mathcal{A}$. -/
theorem not_exists_estimator_lt_delayAmbiguity_floor {δ c_ev : ℝ}
    (hA_ne : A.Nonempty) (hA : IsCompact A) (hcont : ContinuousOn (endWindowState F k) A)
    (hδ : 0 ≤ δ) (hc_ev : 0 < c_ev) (hlow : ∀ x : X, c_ev * ‖x‖ ≤ ‖ι x‖) :
    ¬ ∃ (T_hat : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) →
          C(Ω, EuclideanSpace ℝ (Fin d_x))) (B : ℝ),
        B < (1 / 2 : ℝ) * c_ev * delayAmbiguity ι sensors proj F k A (2 * δ) ∧
        ∀ a ∈ A, ∀ y : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))),
          ‖y - forwardDelayMap ι sensors proj F k a‖ ≤ δ →
            ‖T_hat y - ι (endWindowState F k a)‖ ≤ B := by
  rintro ⟨T_hat, B, hB, herr⟩
  exact hB.not_ge (delayAmbiguity_floor_le_of_uniform_bound hA_ne hA hcont hδ hc_ev hlow herr)

/-- Specialization of the minimax error floor to $X = C^0(\Omega, \mathbb{R}^{d_x})$ with identity
embedding $\iota = \mathrm{id}$ ($c_{\mathrm{ev}} = 1$). -/
theorem not_exists_estimator_lt_half_delayAmbiguity_id
    {F_id : EuclideanSpace ℝ (Fin d_μ) →
      C(Ω, EuclideanSpace ℝ (Fin d_x)) → C(Ω, EuclideanSpace ℝ (Fin d_x))}
    {A_id : Set (AugmentedState d_μ C(Ω, EuclideanSpace ℝ (Fin d_x)))} {δ : ℝ}
    (hA_ne : A_id.Nonempty) (hA : IsCompact A_id)
    (hcont : ContinuousOn (endWindowState F_id k) A_id) (hδ : 0 ≤ δ) :
    ¬ ∃ (T_hat : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) →
          C(Ω, EuclideanSpace ℝ (Fin d_x))) (B : ℝ),
        B < (1 / 2 : ℝ) *
          delayAmbiguity (ContinuousLinearMap.id ℝ C(Ω, EuclideanSpace ℝ (Fin d_x)))
            sensors proj F_id k A_id (2 * δ) ∧
        ∀ a ∈ A_id, ∀ y : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))),
          ‖y - forwardDelayMap (ContinuousLinearMap.id ℝ C(Ω, EuclideanSpace ℝ (Fin d_x)))
              sensors proj F_id k a‖ ≤ δ →
            ‖T_hat y - endWindowState F_id k a‖ ≤ B := by
  rintro ⟨T_hat, B, hB, herr⟩
  have hle := delayAmbiguity_floor_le_of_uniform_bound hA_ne hA hcont hδ zero_lt_one
    (fun _ ↦ by simp) herr
  linarith

end MinimaxErrorFloor

end Papers.arxiv_2602_04201
