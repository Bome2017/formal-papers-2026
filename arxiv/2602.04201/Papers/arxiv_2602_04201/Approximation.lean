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

public import Papers.arxiv_2602_04201.Stability
public import PaperLib.Topology.MetricSpace.ManeProjection
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal

import Mathlib.Topology.TietzeExtension

/-!
# STRIDE Operator Factorization and Feedforward Neural Network Approximation

Formalizes Section 3.4 and Appendix A.2 of Yanjie Tong and Peng Chen, *From Sparse Sensors to
Continuous
Fields: STRIDE for Spatiotemporal Reconstruction* (`arXiv:2602.04201v1`), under standard Lean
axioms: exact Mañé--STRIDE factorization $T(\boldsymbol{y})(\boldsymbol{\xi}) =
D(\boldsymbol{\xi}, H(\boldsymbol{y}))$ for $d_z > 2 \overline{\dim}_{\mathrm{B}}(\mathcal{A}_X)$,
Euclidean spatial-latent concatenation `spatialLatentConcat`, unit-thickened latent Tietze
extensions on $Z + \overline{B}(0, 1)$, and uniform feedforward neural network approximation.

## Main declarations

- `Papers.arxiv_2602_04201.exists_stride_exact_factorization`,
  `Papers.arxiv_2602_04201.exists_stride_exact_factorization_of_forwardInvariant`,
  `Papers.arxiv_2602_04201.exists_stride_exact_factorization_continuous`.
- `Papers.arxiv_2602_04201.spatialLatentConcat`, `Papers.arxiv_2602_04201.thickenedLatentSet`,
  `Papers.arxiv_2602_04201.exists_continuous_extension_euclideanSpace`,
  `Papers.arxiv_2602_04201.exists_continuous_extension_and_delta_concat`.
- `Papers.arxiv_2602_04201.strideWindowEncoderNN`,
  `Papers.arxiv_2602_04201.strideSpatialDecoderNN`,
  `Papers.arxiv_2602_04201.not_isPolynomialFun_sigmoid`,
  `Papers.arxiv_2602_04201.exists_stride_feedforward_approx`,
  `Papers.arxiv_2602_04201.exists_stride_feedforward_approx_of_forwardInvariant`,
  `Papers.arxiv_2602_04201.exists_stride_sigmoid_feedforward_approx`,
  `Papers.arxiv_2602_04201.operator_factorization_and_approx`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2602.04201v1`):
  Section 3.4 and Appendix A.2.

## Formalization Notes

See `README.md#formalization-notes` for the latent-neighborhood Tietze extension note on
Appendix A.2.
-/

public section

namespace Papers.arxiv_2602_04201

open Bornology Filter Function Metric Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### Exact Mañé--STRIDE Factorization -/

section ExactFactorization
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] {d_μ d_x d_o N_s : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x))} {sensors : Fin N_s → Ω}
variable {proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o)}
variable {F : EuclideanSpace ℝ (Fin d_μ) → X → X} {k : ℕ} {A : Set (AugmentedState d_μ X)}
variable {Ψ : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → AugmentedState d_μ X} {L_Φ L_Ψ : ℝ}

/-- Coordinatewise Tietze extension of a continuous `EuclideanSpace ℝ (Fin d_out)`-valued map on a
closed subset `K` of a normal topological space `P` to a globally continuous map on `P`. -/
theorem exists_continuous_extension_euclideanSpace {P : Type*} [TopologicalSpace P] [NormalSpace P]
    {K : Set P} (hK : IsClosed K) {d_out : ℕ} {f : P → EuclideanSpace ℝ (Fin d_out)}
    (hf : ContinuousOn f K) :
    ∃ f_ext : P → EuclideanSpace ℝ (Fin d_out), Continuous f_ext ∧ Set.EqOn f_ext f K := by
  classical
  have hcoord : ∀ j : Fin d_out, ∃ G : C(P, ℝ), G.restrict K = ⟨fun p : K ↦ (f p.val).ofLp j,
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
        (continuousOn_iff_continuous_domRestrict.mp hf)⟩ := fun j ↦
    ContinuousMap.exists_restrict_eq hK _
  choose G hG using hcoord
  refine ⟨fun p ↦ WithLp.toLp 2 (fun j : Fin d_out ↦ G j p),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (G j).continuous), fun p hp ↦ ?_⟩
  ext j; simpa using congrArg (fun g : C(K, ℝ) ↦ g ⟨p, hp⟩) (hG j)

/-- **Exact Mañé--STRIDE Factorization**: under finite-dimensional complexity of $\mathcal{A}$,
stable delay observability, forward invariance of $\mathcal{A}_X$ under $G_k$, and
$d_z > 2 \overline{\dim}_{\mathrm{B}}(\mathcal{A}_X)$, there exist an injective bounded linear
projection $E : X \to_L \mathbb{R}^{d_z}$ on $\mathcal{A}_X$, compact latent set
$Z = E(\mathcal{A}_X)$, exact window encoder $H(\boldsymbol{y}) = E(G_k(\Psi(\boldsymbol{y})))$
mapping $Y$ continuously into $Z$, and exact spatial decoder $D$ continuous on $\Omega \times Z$
with $T(\boldsymbol{y})(\boldsymbol{\xi}) = D(\boldsymbol{\xi}, H(\boldsymbol{y}))$ on
$Y \times \Omega$. -/
theorem exists_stride_exact_factorization (hA : HasFiniteDimComplexity A)
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    (hmapsG : MapsTo (endWindowState F k) A (stateProjection A))
    (hcontG : ContinuousOn (endWindowState F k) A)
    {d_z : ℕ} (hdz : 2 * Metric.realUpperBoxDim (stateProjection A) < (d_z : ℝ)) :
    ∃ (E : X →L[ℝ] EuclideanSpace ℝ (Fin d_z)) (Z : Set (EuclideanSpace ℝ (Fin d_z)))
      (H : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → EuclideanSpace ℝ (Fin d_z))
      (D : Ω × EuclideanSpace ℝ (Fin d_z) → EuclideanSpace ℝ (Fin d_x)),
      InjOn E (stateProjection A) ∧ Z = E '' stateProjection A ∧ IsCompact Z ∧
      H = (fun y ↦ E (endWindowState F k (Ψ y))) ∧
      MapsTo H (delayWindowSet ι sensors proj F k A) Z ∧
      ContinuousOn H (delayWindowSet ι sensors proj F k A) ∧ ContinuousOn D (Set.univ ×ˢ Z) ∧
      (∀ y ∈ delayWindowSet ι sensors proj F k A, ∀ ξ : Ω,
        reconstructOp ι F k Ψ y ξ = strideEval H D y ξ) := by
  obtain ⟨E, hE_inj, E_inv, _, hEinv_cont, hEinv_left, _⟩ :=
    Metric.exists_continuousLinearMap_injOn_of_two_mul_realUpperBoxDim_lt
      hA.isCompact_stateProjection hA.hasFiniteUpperBoxDim_stateProjection hdz
  let Z : Set (EuclideanSpace ℝ (Fin d_z)) := E '' stateProjection A
  let H : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → EuclideanSpace ℝ (Fin d_z) :=
    fun y ↦ E (endWindowState F k (Ψ y))
  let D : Ω × EuclideanSpace ℝ (Fin d_z) → EuclideanSpace ℝ (Fin d_x) := fun p ↦ (ι (E_inv p.2)) p.1
  have hH_maps : MapsTo H (delayWindowSet ι sensors proj F k A) Z := fun y hy ↦
    ⟨endWindowState F k (Ψ y), hmapsG (hobs.mapsTo hy), rfl⟩
  have hH_cont : ContinuousOn H (delayWindowSet ι sensors proj F k A) :=
    E.continuous.comp_continuousOn (hcontG.comp hobs.continuousOn_inverse hobs.mapsTo)
  have hD_cont : ContinuousOn D (Set.univ ×ˢ Z) := by
    have hpair : ContinuousOn (fun p : Ω × EuclideanSpace ℝ (Fin d_z) ↦ (p.1, E_inv p.2))
        (Set.univ ×ˢ Z) :=
      continuousOn_fst.prodMk (hEinv_cont.comp continuousOn_snd (fun _ hp ↦ hp.2))
    exact (continuous_eval_embed ι).comp_continuousOn hpair
  refine ⟨E, Z, H, D, hE_inj, rfl, hA.isCompact_stateProjection.image E.continuous, rfl,
    hH_maps, hH_cont, hD_cont, fun y hy ξ ↦ ?_⟩
  rw [reconstructOp_apply, strideEval_apply]
  change (ι (endWindowState F k (Ψ y))) ξ = (ι (E_inv (E (endWindowState F k (Ψ y))))) ξ
  rw [hEinv_left _ (hmapsG (hobs.mapsTo hy))]

/-- Specialization of `exists_stride_exact_factorization` directly consuming a forward-invariant
fiber family `IsForwardInvariantFamily P F A_fiber`. -/
theorem exists_stride_exact_factorization_of_forwardInvariant
    {P : Set (EuclideanSpace ℝ (Fin d_μ))} {A_fiber : EuclideanSpace ℝ (Fin d_μ) → Set X}
    (hinv : IsForwardInvariantFamily P F A_fiber)
    (hA : HasFiniteDimComplexity (augmentedInvariantSet P A_fiber))
    (hobs : StableDelayObservability ι sensors proj F k
      (augmentedInvariantSet P A_fiber) Ψ L_Φ L_Ψ)
    (hcontG : ContinuousOn (endWindowState F k) (augmentedInvariantSet P A_fiber)) {d_z : ℕ}
    (hdz : 2 * Metric.realUpperBoxDim
      (stateProjection (augmentedInvariantSet P A_fiber)) < (d_z : ℝ)) :
    ∃ (E : X →L[ℝ] EuclideanSpace ℝ (Fin d_z)) (Z : Set (EuclideanSpace ℝ (Fin d_z)))
      (H : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → EuclideanSpace ℝ (Fin d_z))
      (D : Ω × EuclideanSpace ℝ (Fin d_z) → EuclideanSpace ℝ (Fin d_x)),
      InjOn E (stateProjection (augmentedInvariantSet P A_fiber)) ∧
      Z = E '' stateProjection (augmentedInvariantSet P A_fiber) ∧ IsCompact Z ∧
      H = (fun y ↦ E (endWindowState F k (Ψ y))) ∧
      MapsTo H (delayWindowSet ι sensors proj F k (augmentedInvariantSet P A_fiber)) Z ∧
      ContinuousOn H (delayWindowSet ι sensors proj F k (augmentedInvariantSet P A_fiber)) ∧
      ContinuousOn D (Set.univ ×ˢ Z) ∧
      (∀ y ∈ delayWindowSet ι sensors proj F k (augmentedInvariantSet P A_fiber), ∀ ξ : Ω,
        reconstructOp ι F k Ψ y ξ = strideEval H D y ξ) :=
  exists_stride_exact_factorization hA hobs (hinv.mapsTo_endWindowState k) hcontG hdz

/-- Globally continuous Tietze-extended version of `exists_stride_exact_factorization` when
`Ω × EuclideanSpace ℝ (Fin d_z)` is a `NormalSpace`. -/
theorem exists_stride_exact_factorization_continuous
    {d_z : ℕ} [NormalSpace (Ω × EuclideanSpace ℝ (Fin d_z))]
    (hA : HasFiniteDimComplexity A) (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    (hmapsG : MapsTo (endWindowState F k) A (stateProjection A))
    (hcontG : ContinuousOn (endWindowState F k) A)
    (hdz : 2 * Metric.realUpperBoxDim (stateProjection A) < (d_z : ℝ)) :
    ∃ (E : X →L[ℝ] EuclideanSpace ℝ (Fin d_z)) (Z : Set (EuclideanSpace ℝ (Fin d_z)))
      (H : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → EuclideanSpace ℝ (Fin d_z))
      (D : Ω × EuclideanSpace ℝ (Fin d_z) → EuclideanSpace ℝ (Fin d_x)),
      InjOn E (stateProjection A) ∧ Z = E '' stateProjection A ∧ IsCompact Z ∧
      (∀ y ∈ delayWindowSet ι sensors proj F k A, H y = E (endWindowState F k (Ψ y))) ∧
      MapsTo H (delayWindowSet ι sensors proj F k A) Z ∧ Continuous H ∧ Continuous D ∧
      (∀ y ∈ delayWindowSet ι sensors proj F k A, ∀ ξ : Ω,
        reconstructOp ι F k Ψ y ξ = strideEval H D y ξ) := by
  obtain ⟨E, Z, H₀, D₀, hE_inj, hZ_eq, hZ_comp, hH₀_eq, hH₀_maps, hH₀_cont, hD₀_cont, hfact⟩ :=
    exists_stride_exact_factorization hA hobs hmapsG hcontG hdz
  obtain ⟨H, hH_cont, hH_eqOn⟩ := exists_continuous_extension_euclideanSpace
    (hobs.isCompact_delayWindowSet hA.isCompact).isClosed hH₀_cont
  obtain ⟨D, hD_cont, hD_eqOn⟩ := exists_continuous_extension_euclideanSpace
    (isClosed_univ.prod hZ_comp.isClosed) hD₀_cont
  refine ⟨E, Z, H, D, hE_inj, hZ_eq, hZ_comp, fun y hy ↦ by rw [hH_eqOn hy, hH₀_eq],
    fun y hy ↦ by rw [hH_eqOn hy]; exact hH₀_maps hy, hH_cont, hD_cont, fun y hy ξ ↦ ?_⟩
  rw [hfact y hy ξ, strideEval_apply, strideEval_apply, hH_eqOn hy,
    hD_eqOn ⟨Set.mem_univ ξ, hH₀_maps hy⟩]
end ExactFactorization

/-! ### Euclidean Spatial-Latent Concatenation Equivalence -/

section SpatialLatentConcat
/-- Homeomorphism identifying spatial-latent pairs
$(\boldsymbol{\xi}, \boldsymbol{z}) \in \mathbb{R}^{d_\xi} \times \mathbb{R}^{d_z}$ with
concatenated Euclidean vectors in $\mathbb{R}^{d_\xi + d_z}$ via `Fin.append`. -/
noncomputable def spatialLatentConcat (d_ξ d_z : ℕ) :
    EuclideanSpace ℝ (Fin d_ξ) × EuclideanSpace ℝ (Fin d_z) ≃ₜ
      EuclideanSpace ℝ (Fin (d_ξ + d_z)) where
  toFun p := WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)
  invFun w := (WithLp.toLp 2 fun i : Fin d_ξ ↦ w.ofLp (Fin.castAdd d_z i),
    WithLp.toLp 2 fun j : Fin d_z ↦ w.ofLp (Fin.natAdd d_ξ j))
  left_inv p := by
    ext i
    · exact Fin.append_left p.1.ofLp p.2.ofLp i
    · exact Fin.append_right p.1.ofLp p.2.ofLp i
  right_inv w := by
    ext r; exact Fin.addCases (fun i ↦ Fin.append_left _ _ i) (fun j ↦ Fin.append_right _ _ j) r
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ Fin.addCases (fun i ↦ ?_)
      (fun j ↦ ?_) r)
    · have h : (fun p : EuclideanSpace ℝ (Fin d_ξ) × EuclideanSpace ℝ (Fin d_z) ↦
          Fin.append p.1.ofLp p.2.ofLp (Fin.castAdd d_z i)) = fun p ↦ p.1.ofLp i :=
        funext fun p ↦ Fin.append_left p.1.ofLp p.2.ofLp i
      exact h ▸ (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    · have h : (fun p : EuclideanSpace ℝ (Fin d_ξ) × EuclideanSpace ℝ (Fin d_z) ↦
          Fin.append p.1.ofLp p.2.ofLp (Fin.natAdd d_ξ j)) = fun p ↦ p.2.ofLp j :=
        funext fun p ↦ Fin.append_right p.1.ofLp p.2.ofLp j
      exact h ▸ (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  continuous_invFun :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (continuous_apply
      (Fin.castAdd d_z i)).comp (PiLp.continuous_ofLp 2 _))).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (continuous_apply
        (Fin.natAdd d_ξ j)).comp (PiLp.continuous_ofLp 2 _)))

lemma spatialLatentConcat_def (d_ξ d_z : ℕ) (ξ : EuclideanSpace ℝ (Fin d_ξ))
    (z : EuclideanSpace ℝ (Fin d_z)) :
    spatialLatentConcat d_ξ d_z (ξ, z) = WithLp.toLp 2 (Fin.append ξ.ofLp z.ofLp) := by rfl
@[simp, grind =] lemma ofLp_spatialLatentConcat (d_ξ d_z : ℕ) (ξ : EuclideanSpace ℝ (Fin d_ξ))
    (z : EuclideanSpace ℝ (Fin d_z)) :
    (spatialLatentConcat d_ξ d_z (ξ, z)).ofLp = Fin.append ξ.ofLp z.ofLp := by rfl
@[simp, grind =] lemma spatialLatentConcat_symm_apply (d_ξ d_z : ℕ)
    (w : EuclideanSpace ℝ (Fin (d_ξ + d_z))) :
    (spatialLatentConcat d_ξ d_z).symm w =
      (WithLp.toLp 2 fun i : Fin d_ξ ↦ w.ofLp (Fin.castAdd d_z i),
       WithLp.toLp 2 fun j : Fin d_z ↦ w.ofLp (Fin.natAdd d_ξ j)) := by rfl

private lemma spatialLatentConcat_sub (d_ξ d_z : ℕ) (ξ ξ' : EuclideanSpace ℝ (Fin d_ξ))
    (z z' : EuclideanSpace ℝ (Fin d_z)) :
    spatialLatentConcat d_ξ d_z (ξ, z) - spatialLatentConcat d_ξ d_z (ξ', z') =
      spatialLatentConcat d_ξ d_z (ξ - ξ', z - z') := by
  ext r; exact Fin.addCases (fun i ↦ by simp [spatialLatentConcat_def])
    (fun j ↦ by simp [spatialLatentConcat_def]) r

/-- Exact squared $\ell^2$ norm identity for `spatialLatentConcat`. -/
theorem norm_sq_spatialLatentConcat (d_ξ d_z : ℕ) (ξ : EuclideanSpace ℝ (Fin d_ξ))
    (z : EuclideanSpace ℝ (Fin d_z)) :
    ‖spatialLatentConcat d_ξ d_z (ξ, z)‖ ^ 2 = ‖ξ‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by simp [spatialLatentConcat_def]

/-- Exact squared $\ell^2$ difference norm identity for `spatialLatentConcat`. -/
theorem norm_sq_spatialLatentConcat_sub (d_ξ d_z : ℕ)
    (ξ ξ' : EuclideanSpace ℝ (Fin d_ξ)) (z z' : EuclideanSpace ℝ (Fin d_z)) :
    ‖spatialLatentConcat d_ξ d_z (ξ, z) - spatialLatentConcat d_ξ d_z (ξ', z')‖ ^ 2 =
      ‖ξ - ξ'‖ ^ 2 + ‖z - z'‖ ^ 2 := by
  rw [spatialLatentConcat_sub, norm_sq_spatialLatentConcat]

/-- At fixed spatial coordinate $\boldsymbol{\xi}$, `spatialLatentConcat` is isometric in
$\boldsymbol{z}$. -/
theorem norm_spatialLatentConcat_sub_snd (d_ξ d_z : ℕ) (ξ : EuclideanSpace ℝ (Fin d_ξ))
    (z z' : EuclideanSpace ℝ (Fin d_z)) :
    ‖spatialLatentConcat d_ξ d_z (ξ, z) - spatialLatentConcat d_ξ d_z (ξ, z')‖ = ‖z - z'‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_spatialLatentConcat_sub, sub_self, norm_zero, sq, mul_zero, zero_add]

/-- Compactness preservation of `spatialLatentConcat` on $\Omega_{\mathrm{set}} \times Z'$. -/
theorem isCompact_spatialLatentConcat_image {d_ξ d_z : ℕ}
    {Ω_set : Set (EuclideanSpace ℝ (Fin d_ξ))} {Z' : Set (EuclideanSpace ℝ (Fin d_z))}
    (hΩ : IsCompact Ω_set) (hZ' : IsCompact Z') :
    IsCompact (spatialLatentConcat d_ξ d_z '' (Ω_set ×ˢ Z')) :=
  (hΩ.prod hZ').image (spatialLatentConcat d_ξ d_z).continuous

/-- Continuity of the inverse projection `(spatialLatentConcat d_ξ d_z).symm`. -/
theorem continuous_spatialLatentConcat_symm (d_ξ d_z : ℕ) :
    Continuous ((spatialLatentConcat d_ξ d_z).symm) :=
  (spatialLatentConcat d_ξ d_z).continuous_invFun
end SpatialLatentConcat

/-! ### Thickened Compact Latent Neighborhood, Tietze Extension, and Uniform Modulus -/

section ThickenedLatentExtension
/-- Unit-thickened latent set $Z_{\mathrm{thick}} := Z + \overline{B}(0, 1) \subseteq
\mathbb{R}^{d_z}$ capturing all latent neural perturbations within Euclidean distance $1$ of $Z$. -/
noncomputable def thickenedLatentSet {d_z : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d_z))) :
    Set (EuclideanSpace ℝ (Fin d_z)) :=
  Z + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d_z)) 1
lemma thickenedLatentSet_def {d_z : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d_z))) :
    thickenedLatentSet Z = Z + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d_z)) 1 := by rfl
@[simp, grind =] lemma mem_thickenedLatentSet_iff {d_z : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d_z))}
    {z' : EuclideanSpace ℝ (Fin d_z)} :
    z' ∈ thickenedLatentSet Z ↔ ∃ z ∈ Z, ‖z' - z‖ ≤ 1 := by
  rw [thickenedLatentSet_def, Set.mem_add]
  refine ⟨fun ⟨z, hz, u, hu, hzu⟩ ↦ ⟨z, hz, by
    subst hzu; simpa [Metric.mem_closedBall, dist_zero_right] using hu⟩,
    fun ⟨z, hz, hnorm⟩ ↦ ⟨z, hz, z' - z,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm, add_sub_cancel z z'⟩⟩

/-- The original latent set $Z$ is contained in `thickenedLatentSet Z`. -/
theorem subset_thickenedLatentSet {d_z : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d_z))) :
    Z ⊆ thickenedLatentSet Z := fun z hz ↦ mem_thickenedLatentSet_iff.mpr ⟨z, hz, by simp⟩

/-- Any point within Euclidean distance $1$ of some $z \in Z$ lies in `thickenedLatentSet Z`. -/
theorem mem_thickenedLatentSet_of_norm_sub_le_one {d_z : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin d_z))} {z z' : EuclideanSpace ℝ (Fin d_z)}
    (hz : z ∈ Z) (hdist : ‖z - z'‖ ≤ 1) : z' ∈ thickenedLatentSet Z :=
  mem_thickenedLatentSet_iff.mpr ⟨z, hz, by rwa [norm_sub_rev]⟩

/-- Unit thickening preserves compactness: if $Z$ is compact, so is $Z + \overline{B}(0, 1)$. -/
theorem isCompact_thickenedLatentSet {d_z : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d_z))}
    (hZ : IsCompact Z) : IsCompact (thickenedLatentSet Z) :=
  hZ.add (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d_z)) 1)

/-- Tietze extension and Heine--Cantor modulus selection on $\Omega_{\mathrm{set}} \times
(Z + \overline{B}(0, 1))$: any spatial decoder $D$ continuous on $\Omega_{\mathrm{set}} \times Z$
extends to a globally continuous map $D_{\mathrm{ext}} : \mathbb{R}^{d_\xi + d_z} \to
\mathbb{R}^{d_x}$ agreeing with $D$ on $\Omega_{\mathrm{set}} \times Z$ with $\delta \in (0, 1]$
controlling $\|D_{\mathrm{ext}}(\boldsymbol{\xi}, \boldsymbol{z}) -
D_{\mathrm{ext}}(\boldsymbol{\xi}, \boldsymbol{z}')\| < \eta$ whenever
$\|\boldsymbol{z} - \boldsymbol{z}'\| \le \delta$ on $Z_{\mathrm{thick}}$. -/
theorem exists_continuous_extension_and_delta_concat {d_ξ d_z d_x : ℕ}
    {Ω_set : Set (EuclideanSpace ℝ (Fin d_ξ))} {Z : Set (EuclideanSpace ℝ (Fin d_z))}
    (hΩ : IsCompact Ω_set) (hZ : IsCompact Z)
    {D : ↥Ω_set × EuclideanSpace ℝ (Fin d_z) → EuclideanSpace ℝ (Fin d_x)}
    (hD : ContinuousOn D (Set.univ ×ˢ Z)) {η : ℝ} (hη : 0 < η) :
    ∃ (D_ext : EuclideanSpace ℝ (Fin (d_ξ + d_z)) → EuclideanSpace ℝ (Fin d_x)) (δ : ℝ),
      Continuous D_ext ∧ (∀ (ξ : ↥Ω_set) (z : EuclideanSpace ℝ (Fin d_z)), z ∈ Z →
        D_ext (spatialLatentConcat d_ξ d_z (ξ.val, z)) = D (ξ, z)) ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ (ξ : ↥Ω_set) (z z' : EuclideanSpace ℝ (Fin d_z)),
        z ∈ thickenedLatentSet Z → z' ∈ thickenedLatentSet Z → ‖z - z'‖ ≤ δ →
          ‖D_ext (spatialLatentConcat d_ξ d_z (ξ.val, z)) -
            D_ext (spatialLatentConcat d_ξ d_z (ξ.val, z'))‖ < η) := by
  classical
  let K₀ : Set (EuclideanSpace ℝ (Fin (d_ξ + d_z))) := spatialLatentConcat d_ξ d_z '' (Ω_set ×ˢ Z)
  let D₀ : EuclideanSpace ℝ (Fin (d_ξ + d_z)) → EuclideanSpace ℝ (Fin d_x) := fun w ↦
    let p := (spatialLatentConcat d_ξ d_z).symm w
    if hξ : p.1 ∈ Ω_set then D (⟨p.1, hξ⟩, p.2) else 0
  have hD₀_cont : ContinuousOn D₀ K₀ := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    let ψ : ↥K₀ → ↥Ω_set × EuclideanSpace ℝ (Fin d_z) := fun w ↦
      have hw : (spatialLatentConcat d_ξ d_z).symm w.val ∈ Ω_set ×ˢ Z := by
        rcases w.2 with ⟨p, hp, hpw⟩; simpa [← hpw] using hp
      (⟨((spatialLatentConcat d_ξ d_z).symm w.val).1, hw.1⟩,
        ((spatialLatentConcat d_ξ d_z).symm w.val).2)
    have hψ_cont : Continuous ψ :=
      ((continuous_fst.comp ((continuous_spatialLatentConcat_symm d_ξ d_z).comp
        continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_snd.comp ((continuous_spatialLatentConcat_symm d_ξ d_z).comp
          continuous_subtype_val))
    have hψ_maps : ∀ w : ↥K₀, ψ w ∈ (Set.univ ×ˢ Z) := fun w ↦ by
      rcases w.2 with ⟨p, hp, hpw⟩; exact ⟨Set.mem_univ _, by dsimp [ψ]; simpa [← hpw] using hp.2⟩
    have hdom : K₀.domRestrict D₀ = fun w : ↥K₀ ↦ D (ψ w) := funext fun w ↦ by
      rcases w.2 with ⟨p, hp, hpw⟩
      have hw1 : ((spatialLatentConcat d_ξ d_z).symm w.val).1 ∈ Ω_set := by simpa [← hpw] using hp.1
      change D₀ w.val = D (ψ w); dsimp only [D₀, ψ]; rw [dite_eq_left_of_eq_true (eq_true hw1)]
    rw [hdom]; exact hD.comp_continuous hψ_cont hψ_maps
  obtain ⟨D_ext, hD_ext_cont, hD_ext_eqOn⟩ := exists_continuous_extension_euclideanSpace
    (isCompact_spatialLatentConcat_image hΩ hZ).isClosed hD₀_cont
  have huc : UniformContinuousOn D_ext
      (spatialLatentConcat d_ξ d_z '' (Ω_set ×ˢ thickenedLatentSet Z)) :=
    (isCompact_spatialLatentConcat_image hΩ
      (isCompact_thickenedLatentSet hZ)).uniformContinuousOn_of_continuous hD_ext_cont.continuousOn
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨D_ext, min (δ₀ / 2) 1, hD_ext_cont, fun ξ z hz ↦ ?_,
    lt_min (half_pos hδ₀) zero_lt_one, min_le_right _ _, fun ξ z z' hz hz' hdist ↦ ?_⟩
  · rw [hD_ext_eqOn ⟨(ξ.val, z), ⟨ξ.2, hz⟩, rfl⟩]
    dsimp only [D₀]; rw [Homeomorph.symm_apply_apply, dite_eq_left_of_eq_true (eq_true ξ.2)]
  · have hdist_lt : dist (spatialLatentConcat d_ξ d_z (ξ.val, z))
        (spatialLatentConcat d_ξ d_z (ξ.val, z')) < δ₀ := by
      rw [dist_eq_norm, norm_spatialLatentConcat_sub_snd]
      exact hdist.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
    simpa [dist_eq_norm] using hmod _ ⟨(ξ.val, z), ⟨ξ.2, hz⟩, rfl⟩
      _ ⟨(ξ.val, z'), ⟨ξ.2, hz'⟩, rfl⟩ hdist_lt
end ThickenedLatentExtension

/-! ### Feedforward Neural Network Uniform Approximation -/

section FeedforwardApprox
/-- Single-hidden-layer feedforward STRIDE window encoder $\mathbb{R}^{d_{\mathrm{in}}} \to
\mathbb{R}^{d_z}$ induced by `NeuralNetwork.ANN.singleHiddenLayerMulti`. -/
def strideWindowEncoderNN {d_in N_G d_z : ℕ} (W₁_G : Matrix (Fin N_G) (Fin d_in) ℝ)
    (b₁_G : Fin N_G → ℝ) (W₂_G : Matrix (Fin d_z) (Fin N_G) ℝ) (σ : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d_in)) : EuclideanSpace ℝ (Fin d_z) :=
  WithLp.toLp 2 ((NeuralNetwork.ANN.singleHiddenLayerMulti W₁_G b₁_G W₂_G).realize σ y.ofLp)
lemma strideWindowEncoderNN_def {d_in N_G d_z : ℕ} (W₁_G : Matrix (Fin N_G) (Fin d_in) ℝ)
    (b₁_G : Fin N_G → ℝ) (W₂_G : Matrix (Fin d_z) (Fin N_G) ℝ) (σ : ℝ → ℝ) :
    strideWindowEncoderNN W₁_G b₁_G W₂_G σ = fun y ↦ WithLp.toLp 2
      ((NeuralNetwork.ANN.singleHiddenLayerMulti W₁_G b₁_G W₂_G).realize σ y.ofLp) := by rfl
@[simp, grind =] lemma strideWindowEncoderNN_apply {d_in N_G d_z : ℕ}
    (W₁_G : Matrix (Fin N_G) (Fin d_in) ℝ) (b₁_G : Fin N_G → ℝ)
    (W₂_G : Matrix (Fin d_z) (Fin N_G) ℝ) (σ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin d_in)) :
    strideWindowEncoderNN W₁_G b₁_G W₂_G σ y = WithLp.toLp 2
      ((NeuralNetwork.ANN.singleHiddenLayerMulti W₁_G b₁_G W₂_G).realize σ y.ofLp) := by rfl

/-- Single-hidden-layer feedforward STRIDE spatial decoder $\Omega_{\mathrm{set}} \times
\mathbb{R}^{d_z} \to \mathbb{R}^{d_x}$ evaluating `NeuralNetwork.ANN.singleHiddenLayerMulti` on
`Fin.append ξ.val.ofLp z.ofLp`. -/
def strideSpatialDecoderNN {d_ξ d_z N_F d_x : ℕ} {Ω_set : Set (EuclideanSpace ℝ (Fin d_ξ))}
    (W₁_F : Matrix (Fin N_F) (Fin (d_ξ + d_z)) ℝ) (b₁_F : Fin N_F → ℝ)
    (W₂_F : Matrix (Fin d_x) (Fin N_F) ℝ) (σ : ℝ → ℝ)
    (p : ↥Ω_set × EuclideanSpace ℝ (Fin d_z)) : EuclideanSpace ℝ (Fin d_x) :=
  WithLp.toLp 2 ((NeuralNetwork.ANN.singleHiddenLayerMulti W₁_F b₁_F W₂_F).realize σ
    (Fin.append p.1.val.ofLp p.2.ofLp))
lemma strideSpatialDecoderNN_def {d_ξ d_z N_F d_x : ℕ} {Ω_set : Set (EuclideanSpace ℝ (Fin d_ξ))}
    (W₁_F : Matrix (Fin N_F) (Fin (d_ξ + d_z)) ℝ) (b₁_F : Fin N_F → ℝ)
    (W₂_F : Matrix (Fin d_x) (Fin N_F) ℝ) (σ : ℝ → ℝ) :
    strideSpatialDecoderNN (Ω_set := Ω_set) W₁_F b₁_F W₂_F σ = fun p ↦ WithLp.toLp 2
      ((NeuralNetwork.ANN.singleHiddenLayerMulti W₁_F b₁_F W₂_F).realize σ
        (Fin.append p.1.val.ofLp p.2.ofLp)) := by rfl
@[simp, grind =] lemma strideSpatialDecoderNN_apply {d_ξ d_z N_F d_x : ℕ}
    {Ω_set : Set (EuclideanSpace ℝ (Fin d_ξ))} (W₁_F : Matrix (Fin N_F) (Fin (d_ξ + d_z)) ℝ)
    (b₁_F : Fin N_F → ℝ) (W₂_F : Matrix (Fin d_x) (Fin N_F) ℝ) (σ : ℝ → ℝ)
    (p : ↥Ω_set × EuclideanSpace ℝ (Fin d_z)) :
    strideSpatialDecoderNN W₁_F b₁_F W₂_F σ p = WithLp.toLp 2
      ((NeuralNetwork.ANN.singleHiddenLayerMulti W₁_F b₁_F W₂_F).realize σ
        (Fin.append p.1.val.ofLp p.2.ofLp)) := by rfl

/-- Continuity of `strideWindowEncoderNN` for any continuous activation $\sigma$. -/
theorem continuous_strideWindowEncoderNN {d_in N_G d_z : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (W₁_G : Matrix (Fin N_G) (Fin d_in) ℝ) (b₁_G : Fin N_G → ℝ)
    (W₂_G : Matrix (Fin d_z) (Fin N_G) ℝ) : Continuous (strideWindowEncoderNN W₁_G b₁_G W₂_G σ) :=
  (PiLp.continuous_toLp 2 _).comp
    (((NeuralNetwork.ANN.singleHiddenLayerMulti W₁_G b₁_G W₂_G).continuous_realize hσ).comp
      (PiLp.continuous_ofLp 2 _))

/-- Continuity of `strideSpatialDecoderNN` for any continuous activation $\sigma$. -/
theorem continuous_strideSpatialDecoderNN {d_ξ d_z N_F d_x : ℕ}
    {Ω_set : Set (EuclideanSpace ℝ (Fin d_ξ))} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (W₁_F : Matrix (Fin N_F) (Fin (d_ξ + d_z)) ℝ) (b₁_F : Fin N_F → ℝ)
    (W₂_F : Matrix (Fin d_x) (Fin N_F) ℝ) :
    Continuous (strideSpatialDecoderNN (Ω_set := Ω_set) W₁_F b₁_F W₂_F σ) :=
  (PiLp.continuous_toLp 2 _).comp
    (((NeuralNetwork.ANN.singleHiddenLayerMulti W₁_F b₁_F W₂_F).continuous_realize hσ).comp
      ((PiLp.continuous_ofLp 2 _).comp ((spatialLatentConcat d_ξ d_z).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))))

/-- The logistic sigmoid activation `Real.sigmoid` is not a polynomial function. -/
theorem not_isPolynomialFun_sigmoid : ¬ NeuralNetwork.IsPolynomialFun Real.sigmoid := by
  rintro ⟨p, hp⟩
  by_cases hdeg : p.natDegree = 0
  · have h01 : p.eval 0 = p.eval 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]; simp
    rw [hp 0, hp 1] at h01; exact (Real.sigmoid_strictMono zero_lt_one).ne h01
  · let d : ℕ := p.natDegree
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hdeg
    have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
    have hlc_pos : 0 < |p.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
    let M : ℝ := ∑ i ∈ Finset.range d, |p.coeff i|
    let x : ℝ := max 1 ((M + 1) / |p.leadingCoeff|)
    have hx1 : 1 ≤ x := le_max_left _ _
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hpow_ge1 : 1 ≤ x ^ (d - 1) := one_le_pow₀ hx1
    have hlow_sum : |∑ i ∈ Finset.range d, p.coeff i * x ^ i| ≤ M * x ^ (d - 1) := by
      calc |∑ i ∈ Finset.range d, p.coeff i * x ^ i|
        _ ≤ ∑ i ∈ Finset.range d, |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range d, |p.coeff i| * x ^ i := Finset.sum_congr rfl fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le i)]
        _ ≤ ∑ i ∈ Finset.range d, |p.coeff i| * x ^ (d - 1) := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hx1 (Nat.le_pred_of_lt (Finset.mem_range.mp hi))) (abs_nonneg _)
        _ = M * x ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hlead : (M + 1) * x ^ (d - 1) ≤ |p.leadingCoeff * x ^ d| := by
      have hmx : M + 1 ≤ |p.leadingCoeff| * x :=
        (div_le_iff₀' hlc_pos).mp (le_max_right 1 ((M + 1) / |p.leadingCoeff|))
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le d),
        show x ^ d = x * x ^ (d - 1) by rw [← pow_succ', Nat.sub_add_cancel hd_pos], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hmx (pow_nonneg hx_pos.le (d - 1))
    have hge_one : 1 ≤ |p.eval x| := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, ← Polynomial.leadingCoeff]
      have hrev := abs_sub_abs_le_abs_sub (p.leadingCoeff * x ^ d)
        (-(∑ i ∈ Finset.range d, p.coeff i * x ^ i))
      rw [abs_neg, sub_neg_eq_add] at hrev; linarith
    have hsig_lt : |Real.sigmoid x| < 1 :=
      abs_lt.mpr ⟨by linarith [Real.sigmoid_pos x], Real.sigmoid_lt_one x⟩
    rw [← hp x] at hsig_lt; linarith

variable {d_ξ d_μ d_x d_o N_s : ℕ} {Ω_set : Set (EuclideanSpace ℝ (Fin d_ξ))}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : X →L[ℝ] C(↥Ω_set, EuclideanSpace ℝ (Fin d_x))} {sensors : Fin N_s → ↥Ω_set}
variable {proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o)}
variable {F : EuclideanSpace ℝ (Fin d_μ) → X → X} {k : ℕ} {A : Set (AugmentedState d_μ X)}
variable {Ψ : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → AugmentedState d_μ X} {L_Φ L_Ψ : ℝ}

/-- **Feedforward Neural Network Uniform Approximation for STRIDE**: on compact
$\Omega_{\mathrm{set}} \subset \mathbb{R}^{d_\xi}$, under finite-dimensional complexity of
$\mathcal{A}$, stable delay observability, forward invariance of $\mathcal{A}_X$ under $G_k$,
continuity of $G_k$ on $\mathcal{A}$, $d_z > 2 \overline{\dim}_{\mathrm{B}}(\mathcal{A}_X)$,
continuous non-polynomial $\sigma : \mathbb{R} \to \mathbb{R}$, and $\varepsilon > 0$, there exist
compact $Z_{\mathrm{lat}} \subset \mathbb{R}^{d_z}$ and single-hidden-layer networks
`strideWindowEncoderNN` and `strideSpatialDecoderNN` achieving uniform reconstruction error below
$\varepsilon$ on $Y \times \Omega_{\mathrm{set}}$. -/
theorem exists_stride_feedforward_approx (hΩ : IsCompact Ω_set) (hA : HasFiniteDimComplexity A)
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    (hmapsG : MapsTo (endWindowState F k) A (stateProjection A))
    (hcontG : ContinuousOn (endWindowState F k) A)
    {d_z : ℕ} (hdz : 2 * Metric.realUpperBoxDim (stateProjection A) < (d_z : ℝ))
    {σ : ℝ → ℝ} (hσ_cont : Continuous σ) (hσ_nonpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z_lat : Set (EuclideanSpace ℝ (Fin d_z)))
      (N_G : ℕ) (W₁_G : Matrix (Fin N_G) (Fin ((k + 1) * (N_s * d_o))) ℝ)
      (b₁_G : Fin N_G → ℝ) (W₂_G : Matrix (Fin d_z) (Fin N_G) ℝ)
      (N_F : ℕ) (W₁_F : Matrix (Fin N_F) (Fin (d_ξ + d_z)) ℝ)
      (b₁_F : Fin N_F → ℝ) (W₂_F : Matrix (Fin d_x) (Fin N_F) ℝ) (η : ℝ),
      let G_nn := strideWindowEncoderNN W₁_G b₁_G W₂_G σ
      let F_nn := strideSpatialDecoderNN (Ω_set := Ω_set) W₁_F b₁_F W₂_F σ
      IsCompact Z_lat ∧ 0 ≤ η ∧ η < ε ∧ MapsTo G_nn (delayWindowSet ι sensors proj F k A) Z_lat ∧
      Continuous G_nn ∧ Continuous F_nn ∧
      (∀ y ∈ delayWindowSet ι sensors proj F k A, ∀ ξ : ↥Ω_set,
        ‖reconstructOp ι F k Ψ y ξ - strideEval G_nn F_nn y ξ‖ ≤ η) ∧
      (A.Nonempty → Ω_set.Nonempty →
        (⨆ y : ↥(delayWindowSet ι sensors proj F k A), ⨆ ξ : ↥Ω_set,
          ‖reconstructOp ι F k Ψ y.val ξ - strideEval G_nn F_nn y.val ξ‖) < ε) := by
  have _ : CompactSpace ↥Ω_set := isCompact_iff_compactSpace.mp hΩ
  obtain ⟨_, Z, H, D, _, _, hZ_comp, _, hH_maps, hH_cont, hD_cont, hfact⟩ :=
    exists_stride_exact_factorization hA hobs hmapsG hcontG hdz
  obtain ⟨D_ext, δ, hD_ext_cont, hD_ext_eq, hδ_pos, hδ_le_one, hD_ext_mod⟩ :=
    exists_continuous_extension_and_delta_concat hΩ hZ_comp hD_cont (η := ε / 3) (by positivity)
  have hH_coord : ∀ j : Fin d_z,
      ContinuousOn (fun y ↦ (H y).ofLp j) (delayWindowSet ι sensors proj F k A) := fun j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).continuousOn.comp hH_cont
      (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨N_G, W₁_G, b₁_G, W₂_G, hG_approx⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      hσ_cont hσ_nonpoly (hobs.isCompact_delayWindowSet hA.isCompact) hH_coord hδ_pos
  let Z_lat : Set (EuclideanSpace ℝ (Fin d_z)) := thickenedLatentSet Z
  let K_thick : Set (EuclideanSpace ℝ (Fin (d_ξ + d_z))) :=
    spatialLatentConcat d_ξ d_z '' (Ω_set ×ˢ Z_lat)
  have hD_ext_coord : ∀ j : Fin d_x, ContinuousOn (fun w ↦ (D_ext w).ofLp j) K_thick := fun j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).continuousOn.comp
      hD_ext_cont.continuousOn (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨N_F, W₁_F, b₁_F, W₂_F, hF_approx⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial hσ_cont
      hσ_nonpoly (isCompact_spatialLatentConcat_image hΩ (isCompact_thickenedLatentSet hZ_comp))
      hD_ext_coord (ε := ε / 3) (by positivity)
  refine ⟨Z_lat, N_G, W₁_G, b₁_G, W₂_G, N_F, W₁_F, b₁_F, W₂_F, (2 / 3 : ℝ) * ε, ?_⟩
  dsimp only
  let G_nn := strideWindowEncoderNN W₁_G b₁_G W₂_G σ
  let F_nn := strideSpatialDecoderNN (Ω_set := Ω_set) W₁_F b₁_F W₂_F σ
  have hG_dist : ∀ y ∈ delayWindowSet ι sensors proj F k A, ‖H y - G_nn y‖ < δ := fun y hy ↦ by
    rw [norm_sub_rev]; exact (hG_approx y hy).1
  have hG_maps : MapsTo G_nn (delayWindowSet ι sensors proj F k A) Z_lat := fun y hy ↦
    mem_thickenedLatentSet_of_norm_sub_le_one (hH_maps hy) ((hG_dist y hy).le.trans hδ_le_one)
  have hpt : ∀ y ∈ delayWindowSet ι sensors proj F k A, ∀ ξ : ↥Ω_set,
      ‖reconstructOp ι F k Ψ y ξ - strideEval G_nn F_nn y ξ‖ ≤ (2 / 3 : ℝ) * ε := by
    intro y hy ξ
    have h1 : ‖D (ξ, H y) - D_ext (spatialLatentConcat d_ξ d_z (ξ.val, G_nn y))‖ < ε / 3 := by
      rw [← hD_ext_eq ξ (H y) (hH_maps hy)]
      exact hD_ext_mod ξ (H y) (G_nn y) (subset_thickenedLatentSet Z (hH_maps hy))
        (hG_maps hy) (hG_dist y hy).le
    have h2 : ‖D_ext (spatialLatentConcat d_ξ d_z (ξ.val, G_nn y)) - F_nn (ξ, G_nn y)‖ <
        ε / 3 := by
      rw [norm_sub_rev]
      exact (hF_approx (spatialLatentConcat d_ξ d_z (ξ.val, G_nn y))
        ⟨(ξ.val, G_nn y), ⟨ξ.2, hG_maps hy⟩, rfl⟩).1
    have hlt : ‖reconstructOp ι F k Ψ y ξ - strideEval G_nn F_nn y ξ‖ < ε / 3 + ε / 3 := by
      rw [hfact y hy ξ, strideEval_apply, strideEval_apply]
      calc ‖D (ξ, H y) - F_nn (ξ, G_nn y)‖
        _ = ‖(D (ξ, H y) - D_ext (spatialLatentConcat d_ξ d_z (ξ.val, G_nn y))) +
              (D_ext (spatialLatentConcat d_ξ d_z (ξ.val, G_nn y)) - F_nn (ξ, G_nn y))‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖D (ξ, H y) - D_ext (spatialLatentConcat d_ξ d_z (ξ.val, G_nn y))‖ +
              ‖D_ext (spatialLatentConcat d_ξ d_z (ξ.val, G_nn y)) - F_nn (ξ, G_nn y)‖ :=
            norm_add_le _ _
        _ < ε / 3 + ε / 3 := add_lt_add h1 h2
    linarith
  refine ⟨isCompact_thickenedLatentSet hZ_comp, by positivity, by linarith, hG_maps,
    continuous_strideWindowEncoderNN hσ_cont W₁_G b₁_G W₂_G,
    continuous_strideSpatialDecoderNN hσ_cont W₁_F b₁_F W₂_F, hpt, fun ⟨a, ha⟩ ⟨ξ₀, hξ₀⟩ ↦ ?_⟩
  have : Nonempty ↥(delayWindowSet ι sensors proj F k A) :=
    ⟨⟨forwardDelayMap ι sensors proj F k a, mem_delayWindowSet_iff.mpr ⟨a, ha, rfl⟩⟩⟩
  have : Nonempty ↥Ω_set := ⟨⟨ξ₀, hξ₀⟩⟩
  have hsup_le : (⨆ y : ↥(delayWindowSet ι sensors proj F k A), ⨆ ξ : ↥Ω_set,
      ‖reconstructOp ι F k Ψ y.val ξ - strideEval G_nn F_nn y.val ξ‖) ≤ (2 / 3 : ℝ) * ε :=
    ciSup_le fun y ↦ ciSup_le fun ξ ↦ hpt y.val y.2 ξ
  linarith

/-- Forward-invariant fiber family wrapper for `exists_stride_feedforward_approx`. -/
theorem exists_stride_feedforward_approx_of_forwardInvariant
    {P : Set (EuclideanSpace ℝ (Fin d_μ))} {A_fiber : EuclideanSpace ℝ (Fin d_μ) → Set X}
    (hΩ : IsCompact Ω_set) (hinv : IsForwardInvariantFamily P F A_fiber)
    (hA : HasFiniteDimComplexity (augmentedInvariantSet P A_fiber))
    (hobs : StableDelayObservability ι sensors proj F k
      (augmentedInvariantSet P A_fiber) Ψ L_Φ L_Ψ)
    (hcontG : ContinuousOn (endWindowState F k) (augmentedInvariantSet P A_fiber)) {d_z : ℕ}
    (hdz : 2 * Metric.realUpperBoxDim
      (stateProjection (augmentedInvariantSet P A_fiber)) < (d_z : ℝ))
    {σ : ℝ → ℝ} (hσ_cont : Continuous σ) (hσ_nonpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z_lat : Set (EuclideanSpace ℝ (Fin d_z)))
      (N_G : ℕ) (W₁_G : Matrix (Fin N_G) (Fin ((k + 1) * (N_s * d_o))) ℝ)
      (b₁_G : Fin N_G → ℝ) (W₂_G : Matrix (Fin d_z) (Fin N_G) ℝ)
      (N_F : ℕ) (W₁_F : Matrix (Fin N_F) (Fin (d_ξ + d_z)) ℝ)
      (b₁_F : Fin N_F → ℝ) (W₂_F : Matrix (Fin d_x) (Fin N_F) ℝ) (η : ℝ),
      let G_nn := strideWindowEncoderNN W₁_G b₁_G W₂_G σ
      let F_nn := strideSpatialDecoderNN (Ω_set := Ω_set) W₁_F b₁_F W₂_F σ
      IsCompact Z_lat ∧ 0 ≤ η ∧ η < ε ∧
      MapsTo G_nn (delayWindowSet ι sensors proj F k (augmentedInvariantSet P A_fiber)) Z_lat ∧
      Continuous G_nn ∧ Continuous F_nn ∧
      (∀ y ∈ delayWindowSet ι sensors proj F k (augmentedInvariantSet P A_fiber), ∀ ξ : ↥Ω_set,
        ‖reconstructOp ι F k Ψ y ξ - strideEval G_nn F_nn y ξ‖ ≤ η) ∧
      ((augmentedInvariantSet P A_fiber).Nonempty → Ω_set.Nonempty →
        (⨆ y : ↥(delayWindowSet ι sensors proj F k (augmentedInvariantSet P A_fiber)),
          ⨆ ξ : ↥Ω_set,
            ‖reconstructOp ι F k Ψ y.val ξ - strideEval G_nn F_nn y.val ξ‖) < ε) :=
  exists_stride_feedforward_approx hΩ hA hobs (hinv.mapsTo_endWindowState k) hcontG hdz hσ_cont
    hσ_nonpoly hε

/-- Direct logistic sigmoid specialization (`σ = Real.sigmoid`) of
`exists_stride_feedforward_approx`. -/
theorem exists_stride_sigmoid_feedforward_approx (hΩ : IsCompact Ω_set)
    (hA : HasFiniteDimComplexity A) (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    (hmapsG : MapsTo (endWindowState F k) A (stateProjection A))
    (hcontG : ContinuousOn (endWindowState F k) A)
    {d_z : ℕ} (hdz : 2 * Metric.realUpperBoxDim (stateProjection A) < (d_z : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z_lat : Set (EuclideanSpace ℝ (Fin d_z)))
      (N_G : ℕ) (W₁_G : Matrix (Fin N_G) (Fin ((k + 1) * (N_s * d_o))) ℝ)
      (b₁_G : Fin N_G → ℝ) (W₂_G : Matrix (Fin d_z) (Fin N_G) ℝ)
      (N_F : ℕ) (W₁_F : Matrix (Fin N_F) (Fin (d_ξ + d_z)) ℝ)
      (b₁_F : Fin N_F → ℝ) (W₂_F : Matrix (Fin d_x) (Fin N_F) ℝ) (η : ℝ),
      let G_nn := strideWindowEncoderNN W₁_G b₁_G W₂_G Real.sigmoid
      let F_nn := strideSpatialDecoderNN (Ω_set := Ω_set) W₁_F b₁_F W₂_F Real.sigmoid
      IsCompact Z_lat ∧ 0 ≤ η ∧ η < ε ∧
      MapsTo G_nn (delayWindowSet ι sensors proj F k A) Z_lat ∧ Continuous G_nn ∧
      Continuous F_nn ∧
      (∀ y ∈ delayWindowSet ι sensors proj F k A, ∀ ξ : ↥Ω_set,
        ‖reconstructOp ι F k Ψ y ξ - strideEval G_nn F_nn y ξ‖ ≤ η) ∧
      (A.Nonempty → Ω_set.Nonempty →
        (⨆ y : ↥(delayWindowSet ι sensors proj F k A), ⨆ ξ : ↥Ω_set,
          ‖reconstructOp ι F k Ψ y.val ξ - strideEval G_nn F_nn y.val ξ‖) < ε) :=
  exists_stride_feedforward_approx hΩ hA hobs hmapsG hcontG hdz
    (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous not_isPolynomialFun_sigmoid hε

/-- **Operator Factorization and Approximation**: under finite-dimensional complexity of
$\mathcal{A}$, stable delay observability, forward invariance of $\mathcal{A}_X$ under $G_k$, and
continuity of $G_k$ on $\mathcal{A}$, there exists $d_z > 2 d_X$
($d_X := \overline{\dim}_{\mathrm{B}}(\mathcal{A}_X)$), a compact latent set $Z \subset
\mathbb{R}^{d_z}$ with exact continuous STRIDE factorization $T(\boldsymbol{y})(\boldsymbol{\xi}) =
D(\boldsymbol{\xi}, H(\boldsymbol{y}))$, and for every continuous non-polynomial activation
$\sigma$ and $\varepsilon > 0$ a compact latent set $Z_{\mathrm{lat}} \subset \mathbb{R}^{d_z}$ and
single-hidden-layer networks `strideWindowEncoderNN` and `strideSpatialDecoderNN` achieving uniform
error below $\varepsilon$ over $Y \times \Omega_{\mathrm{set}}$. -/
theorem operator_factorization_and_approx (hΩ : IsCompact Ω_set) (hA : HasFiniteDimComplexity A)
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    (hmapsG : MapsTo (endWindowState F k) A (stateProjection A))
    (hcontG : ContinuousOn (endWindowState F k) A)
    {σ : ℝ → ℝ} (hσ_cont : Continuous σ) (hσ_nonpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d_z : ℕ) (Z : Set (EuclideanSpace ℝ (Fin d_z)))
      (H : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → EuclideanSpace ℝ (Fin d_z))
      (D : ↥Ω_set × EuclideanSpace ℝ (Fin d_z) → EuclideanSpace ℝ (Fin d_x))
      (Z_lat : Set (EuclideanSpace ℝ (Fin d_z)))
      (N_G : ℕ) (W₁_G : Matrix (Fin N_G) (Fin ((k + 1) * (N_s * d_o))) ℝ)
      (b₁_G : Fin N_G → ℝ) (W₂_G : Matrix (Fin d_z) (Fin N_G) ℝ)
      (N_F : ℕ) (W₁_F : Matrix (Fin N_F) (Fin (d_ξ + d_z)) ℝ)
      (b₁_F : Fin N_F → ℝ) (W₂_F : Matrix (Fin d_x) (Fin N_F) ℝ) (η : ℝ),
      let G_nn := strideWindowEncoderNN W₁_G b₁_G W₂_G σ
      let F_nn := strideSpatialDecoderNN (Ω_set := Ω_set) W₁_F b₁_F W₂_F σ
      2 * Metric.realUpperBoxDim (stateProjection A) < (d_z : ℝ) ∧ IsCompact Z ∧
      MapsTo H (delayWindowSet ι sensors proj F k A) Z ∧ Continuous H ∧ Continuous D ∧
      (∀ y ∈ delayWindowSet ι sensors proj F k A, ∀ ξ : ↥Ω_set,
        reconstructOp ι F k Ψ y ξ = strideEval H D y ξ) ∧
      IsCompact Z_lat ∧ 0 ≤ η ∧ η < ε ∧
      MapsTo G_nn (delayWindowSet ι sensors proj F k A) Z_lat ∧
      Continuous G_nn ∧
      Continuous F_nn ∧
      (∀ y ∈ delayWindowSet ι sensors proj F k A, ∀ ξ : ↥Ω_set,
        ‖reconstructOp ι F k Ψ y ξ - strideEval G_nn F_nn y ξ‖ ≤ η) ∧
      (A.Nonempty → Ω_set.Nonempty →
        (⨆ y : ↥(delayWindowSet ι sensors proj F k A),
          ⨆ ξ : ↥Ω_set,
            ‖reconstructOp ι F k Ψ y.val ξ - strideEval G_nn F_nn y.val ξ‖) < ε) := by
  have _ : CompactSpace ↥Ω_set := isCompact_iff_compactSpace.mp hΩ
  obtain ⟨d_z, hdz⟩ := exists_nat_gt (2 * Metric.realUpperBoxDim (stateProjection A))
  obtain ⟨_, Z, H, D, _, _, hZ_comp, _, hH_maps, hH_cont, hD_cont, hfact⟩ :=
    exists_stride_exact_factorization_continuous hA hobs hmapsG hcontG hdz
  obtain ⟨Z_lat, N_G, W₁_G, b₁_G, W₂_G, N_F, W₁_F, b₁_F, W₂_F, η,
      hZ_lat_comp, hη_nonneg, hη_lt, hG_maps, hG_cont, hF_cont, hpt, hsup⟩ :=
    exists_stride_feedforward_approx hΩ hA hobs hmapsG hcontG hdz hσ_cont hσ_nonpoly hε
  exact ⟨d_z, Z, H, D, Z_lat, N_G, W₁_G, b₁_G, W₂_G, N_F, W₁_F, b₁_F, W₂_F, η,
    hdz, hZ_comp, hH_maps, hH_cont, hD_cont, hfact,
    hZ_lat_comp, hη_nonneg, hη_lt, hG_maps, hG_cont, hF_cont, hpt, hsup⟩
end FeedforwardApprox
end Papers.arxiv_2602_04201
