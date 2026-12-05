module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Noorizadegan, Sifan Wang, Leevan Ling,
   "Making Gaussian Kolmogorov-Arnold Networks Reliable and Accurate", arXiv:2604.21174 (v3),
   https://arxiv.org/abs/2604.21174, DOI: https://doi.org/10.1016/j.neucom.2026.134771. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21174.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix

/-!
# First-Layer Representational Bottleneck and Large-Scale Collapse

This module formalizes Section 3.2 (Proposition 2, `prop:first_layer_bottleneck`), Appendix B
(`app:first_layer_bottleneck_proof`), and the variable-scale collapse analogue from Section 4.7
of Noorizadegan, Wang, and Ling (`arXiv:2604.21174v3`). All results are proved under standard
Lean axioms.

## Main results

* `first_layer_bottleneck_part_i`, `DeepGaussianKAN.eval_eq_of_firstLayer_eq`: Proposition 2(i),
  equality of first-layer outputs implies equality of final network outputs.
* `first_layer_bottleneck_part_ii`, `DeepGaussianKAN.eval_eq_of_stackedFeature_eq`:
  Proposition 2(ii), equality of stacked first-layer feature vectors implies identical
  first-layer kernel sections and identical network outputs for every `W₀` and downstream map `T`.
* `tendsto_gaussianFeature_atTop`, `tendsto_stackedFeature_atTop`,
  `tendsto_firstLayerFeatureMatrix_atTop`, `tendsto_empiricalKernelMatrix_atTop`,
  `rank_empiricalKernelMatrix_limit`, `tendsto_firstHidden_atTop`,
  `tendsto_firstHidden_sub_atTop`: Proposition 2(iii) and Appendix B, large-scale collapse
  (`ε → ∞`) of features, the empirical kernel matrix (to a rank-one limit), and the first hidden
  representation (to a constant vector).
* `proposition_first_layer_bottleneck`: bundled statement of Proposition 2 combining parts
  (i), (ii), and (iii).
* `tendsto_variableGaussianFeature_atTop`: large-scale collapse for the centerwise variable-scale
  Gaussian feature map of Section 4.7.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21174

open Filter
open scoped Topology BigOperators Matrix

/-! ### Part (i): First-Layer Output Factorization Bottleneck -/

/-- **Proposition 2(i)** (`prop:first_layer_bottleneck`, `eq:same_first_layer_output`,
`eq:same_final_output`): if a network factors as `f = T ∘ G`, then any two inputs with identical
first-layer outputs `G x = G x'` produce identical final outputs `f x = f x'`. -/
theorem first_layer_bottleneck_part_i {α β γ : Type*} {f : α → γ} {G : α → β} {T : β → γ}
    (hf : f = T ∘ G) {x x' : α} (hG : G x = G x') :
    f x = f x' := by
  rw [hf, Function.comp_apply, Function.comp_apply, hG]

/-- Specialization of Proposition 2(i) to a deep Gaussian KAN: if `net.firstLayer x =
net.firstLayer x'`, then `net.eval x = net.eval x'`. -/
theorem DeepGaussianKAN.eval_eq_of_firstLayer_eq {G L : ℕ} (net : DeepGaussianKAN G (L + 1))
    {x x' : Fin (net.widths 0) → ℝ} (hG : net.firstLayer x = net.firstLayer x') :
    net.eval x = net.eval x' := by
  rw [net.eval_eq_downstream_comp_firstLayer, net.eval_eq_downstream_comp_firstLayer, hG]

/-! ### Part (ii): Feature-Map and Kernel-Section Bottleneck -/

/-- **Proposition 2(ii)** (`prop:first_layer_bottleneck`, `eq:same_first_layer_feature`,
`eq:same_kernel_section`, `eq:same_output_from_same_feature`): if two inputs have identical
stacked first-layer feature vectors `Φ(x) = Φ(x')`, then they induce the same first-layer kernel
section `K_0(x, z) = K_0(x', z)` for all `z`, and produce the same network output for every
first-layer weight matrix `W₀` and every downstream map `T`. -/
theorem first_layer_bottleneck_part_ii {G d n_out : ℕ} {β : Type*}
    (c : Fin G → ℝ) (ε : ℝ) {x x' : Fin d → ℝ}
    (hΦ : stackedFeature c ε x = stackedFeature c ε x') :
    (∀ z : Fin d → ℝ, firstLayerKernel c ε x z = firstLayerKernel c ε x' z) ∧
    (∀ (W₀ : Matrix (Fin n_out) (Fin (d * G)) ℝ) (T : (Fin n_out → ℝ) → β),
      T (layerOp c ε W₀ x) = T (layerOp c ε W₀ x')) := by
  refine ⟨fun z ↦ ?_, fun W₀ T ↦ ?_⟩
  · rw [firstLayerKernel_def, firstLayerKernel_def, hΦ]
  · have hG : layerOp c ε W₀ x = layerOp c ε W₀ x' := by
      rw [layerOp_def, layerOp_def, hΦ]
    exact first_layer_bottleneck_part_i rfl hG

/-- Specialization of Proposition 2(ii) to a deep Gaussian KAN: identical stacked first-layer
feature vectors force identical network outputs. -/
theorem DeepGaussianKAN.eval_eq_of_stackedFeature_eq {G L : ℕ}
    (net : DeepGaussianKAN G (L + 1)) {x x' : Fin (net.widths 0) → ℝ}
    (hΦ : stackedFeature net.centers net.eps x = stackedFeature net.centers net.eps x') :
    net.eval x = net.eval x' := by
  apply net.eval_eq_of_firstLayer_eq
  rw [DeepGaussianKAN.firstLayer_def]
  have hlayer : ∀ (W : Matrix (Fin (net.widths 1)) (Fin (net.widths 0 * G)) ℝ),
      layerOp net.centers net.eps W x = layerOp net.centers net.eps W x' := by
    intro W
    rw [layerOp_def, layerOp_def, hΦ]
  exact hlayer (net.weights 0)

/-! ### Part (iii): Large-Scale Collapse as `ε → ∞` -/

private theorem tendsto_exp_neg_sq_div_sq_atTop {α : Type*} {F : Filter α} {u : α → ℝ}
    (hu : Tendsto u F atTop) (r : ℝ) :
    Tendsto (fun a ↦ Real.exp (-(r ^ 2 / (u a) ^ 2))) F (𝓝 1) := by
  have hsq : Tendsto (fun a ↦ (u a) ^ 2) F atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hu
  have hdiv : Tendsto (fun a ↦ r ^ 2 / (u a) ^ 2) F (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hneg : Tendsto (fun a ↦ -(r ^ 2 / (u a) ^ 2)) F (𝓝 0) := by
    simpa using hdiv.neg
  have hexp : Tendsto (fun a ↦ Real.exp (-(r ^ 2 / (u a) ^ 2))) F (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hneg
  simpa [Real.exp_zero] using hexp

/-- Pointwise large-scale limit of the univariate Gaussian feature vector `φ(t) → 1_G` as
`ε → ∞` (Appendix B). -/
theorem tendsto_gaussianFeature_atTop {G : ℕ} (c : Fin G → ℝ) (t : ℝ) :
    Tendsto (fun ε ↦ gaussianFeature c ε t) atTop (𝓝 (fun _ ↦ (1 : ℝ))) := by
  rw [tendsto_pi_nhds]
  intro g
  simpa [gaussianFeature_apply] using
    tendsto_exp_neg_sq_div_sq_atTop tendsto_id (t - c g)

/-- **Proposition 2(iii), pointwise collapse** (`eq:pointwise_feature_collapse`): for every
`x ∈ ℝ^d`, the stacked first-layer feature vector converges to the all-ones vector `1_{dG}` as
`ε → ∞`. -/
theorem tendsto_stackedFeature_atTop {G d : ℕ} (c : Fin G → ℝ) (x : Fin d → ℝ) :
    Tendsto (fun ε ↦ stackedFeature c ε x) atTop (𝓝 (fun _ ↦ (1 : ℝ))) := by
  rw [tendsto_pi_nhds]
  intro k
  have hg := (tendsto_pi_nhds.mp (tendsto_gaussianFeature_atTop c
    (x (finProdFinEquiv.symm k).1))) (finProdFinEquiv.symm k).2
  simpa [stackedFeature_apply] using hg

/-- The all-ones matrix equals the outer product `1_m 1_nᵀ`. -/
theorem onesMatrix_eq_vecMulVec {m n : Type*} :
    Matrix.of (fun (_ : m) (_ : n) ↦ (1 : ℝ)) =
      Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- **Proposition 2(iii), feature matrix collapse** (`eq:matrix_feature_collapse`): on any finite
sample set `X : Fin N → Fin d → ℝ`, the first-layer feature matrix converges to the all-ones
matrix `1_N 1_{dG}ᵀ` as `ε → ∞`. -/
theorem tendsto_firstLayerFeatureMatrix_atTop {G N d : ℕ} (c : Fin G → ℝ)
    (X : Fin N → Fin d → ℝ) :
    Tendsto (fun ε ↦ firstLayerFeatureMatrix c ε X) atTop
      (𝓝 (Matrix.of fun (_ : Fin N) (_ : Fin (d * G)) ↦ (1 : ℝ))) := by
  have hpi :
      Tendsto (fun ε (a : Fin N) (k : Fin (d * G)) ↦ stackedFeature c ε (X a) k) atTop
        (𝓝 (fun (_ : Fin N) (_ : Fin (d * G)) ↦ (1 : ℝ))) := by
    rw [tendsto_pi_nhds]
    intro a
    exact tendsto_stackedFeature_atTop c (X a)
  have hcont : Continuous (Matrix.of : (Fin N → Fin (d * G) → ℝ) →
      Matrix (Fin N) (Fin (d * G)) ℝ) :=
    continuous_matrixOf.mpr continuous_id
  have hmat := (hcont.tendsto _).comp hpi
  have hEq : (fun ε ↦ firstLayerFeatureMatrix c ε X) =
      (fun ε ↦ Matrix.of fun (a : Fin N) (k : Fin (d * G)) ↦ stackedFeature c ε (X a) k) := by
    ext ε a k
    rw [firstLayerFeatureMatrix_def]
  rw [hEq]
  exact hmat

/-- Gram product of the limiting all-ones feature matrix (Appendix B):
`(1_N 1_{dG}ᵀ)(1_{dG} 1_Nᵀ) = (dG) 1_N 1_Nᵀ`. -/
theorem onesMatrix_mul_transpose {N d G : ℕ} :
    Matrix.of (fun (_ : Fin N) (_ : Fin (d * G)) ↦ (1 : ℝ)) *
      (Matrix.of (fun (_ : Fin N) (_ : Fin (d * G)) ↦ (1 : ℝ)))ᵀ =
      ((d * G : ℝ)) • Matrix.of (fun (_ _ : Fin N) ↦ (1 : ℝ)) := by
  ext a b
  simp [Matrix.mul_apply, Matrix.smul_apply]

/-- **Proposition 2(iii), empirical kernel matrix collapse** (`eq:kernel_matrix_collapse`): as
`ε → ∞`, the empirical first-layer kernel matrix `K_0 = Φ Φᵀ` converges to
`(dG) 1_N 1_Nᵀ`. -/
theorem tendsto_empiricalKernelMatrix_atTop {G N d : ℕ} (c : Fin G → ℝ)
    (X : Fin N → Fin d → ℝ) :
    Tendsto (fun ε ↦ empiricalKernelMatrix c ε X) atTop
      (𝓝 (((d * G : ℝ)) • Matrix.of fun (_ _ : Fin N) ↦ (1 : ℝ))) := by
  have hgram :
      Continuous (fun M : Matrix (Fin N) (Fin (d * G)) ℝ ↦ M * Mᵀ) :=
    continuous_id.matrix_mul continuous_id.matrix_transpose
  have hlim := (hgram.tendsto _).comp (tendsto_firstLayerFeatureMatrix_atTop c X)
  have hEq : (fun ε ↦ empiricalKernelMatrix c ε X) =
      (fun ε ↦ firstLayerFeatureMatrix c ε X * (firstLayerFeatureMatrix c ε X)ᵀ) := by
    ext ε a b
    rw [empiricalKernelMatrix_def]
  rw [hEq, ← onesMatrix_mul_transpose]
  exact hlim

/-- **Proposition 2(iii) and Appendix B, rank-one limit**: whenever `N > 0`, `d > 0`, and `G > 0`,
the limiting empirical kernel matrix `(dG) 1_N 1_Nᵀ` has rank exactly `1`. -/
theorem rank_empiricalKernelMatrix_limit {N d G : ℕ} (hN : 0 < N) (hd : 0 < d) (hG : 0 < G) :
    (((d * G : ℝ) • Matrix.of (fun (_ _ : Fin N) ↦ (1 : ℝ)))).rank = 1 := by
  set M : Matrix (Fin N) (Fin N) ℝ := (d * G : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hM_vec : M = Matrix.vecMulVec (fun _ ↦ (d * G : ℝ)) (fun _ ↦ (1 : ℝ)) := by
    ext i j
    simp [M, Matrix.vecMulVec_apply]
  have hle : M.rank ≤ 1 := by
    rw [hM_vec]
    exact Matrix.rank_vecMulVec_le _ _
  have hne : M ≠ 0 := by
    intro h0
    have h00 : M ⟨0, hN⟩ ⟨0, hN⟩ = 0 := by rw [h0]; rfl
    have hpos : (0 : ℝ) < (d : ℝ) * (G : ℝ) := by positivity
    simp only [M, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one] at h00
    linarith
  have hpos_rank : 0 < M.rank := by
    by_contra h0
    have hr0 : M.rank = 0 := Nat.eq_zero_of_not_pos h0
    have hrange : LinearMap.range M.toLin' = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    have hlin0 : M.toLin' = 0 := LinearMap.range_eq_bot.mp hrange
    have hM0 : M = 0 := by
      apply Matrix.toLin'.injective
      simpa using hlin0
    exact hne hM0
  omega

/-- **Proposition 2(iii), first hidden representation limit** (`eq:first_hidden_constant_limit`):
for every input `x`, `G(x) = W^{(0)} Φ(x) → W^{(0)} 1_{dG}` as `ε → ∞`. -/
theorem tendsto_firstHidden_atTop {G d n_out : ℕ} (c : Fin G → ℝ)
    (W₀ : Matrix (Fin n_out) (Fin (d * G)) ℝ) (x : Fin d → ℝ) :
    Tendsto (fun ε ↦ layerOp c ε W₀ x) atTop (𝓝 (W₀ *ᵥ fun _ ↦ (1 : ℝ))) := by
  have hcont : Continuous (fun v : Fin (d * G) → ℝ ↦ W₀ *ᵥ v) :=
    continuous_const.matrix_mulVec continuous_id
  have hlim := (hcont.tendsto _).comp (tendsto_stackedFeature_atTop c x)
  have hEq : (fun ε ↦ layerOp c ε W₀ x) = (fun ε ↦ W₀ *ᵥ stackedFeature c ε x) := by
    ext ε j
    rw [layerOp_def]
  rw [hEq]
  exact hlim

/-- Consequence of `eq:first_hidden_constant_limit`: as `ε → ∞`, the difference between the first
hidden representations of any two inputs `x` and `x'` vanishes. -/
theorem tendsto_firstHidden_sub_atTop {G d n_out : ℕ} (c : Fin G → ℝ)
    (W₀ : Matrix (Fin n_out) (Fin (d * G)) ℝ) (x x' : Fin d → ℝ) :
    Tendsto (fun ε ↦ layerOp c ε W₀ x - layerOp c ε W₀ x') atTop (𝓝 0) := by
  simpa using (tendsto_firstHidden_atTop c W₀ x).sub (tendsto_firstHidden_atTop c W₀ x')

/-- **Proposition 2 (First-layer bottleneck)** (`prop:first_layer_bottleneck`): bundled statement
combining parts (i), (ii), and (iii) on a finite sample set `X : Fin N → Fin d → ℝ`. -/
theorem proposition_first_layer_bottleneck {G d n_out N : ℕ} {β : Type*}
    (c : Fin G → ℝ) (W₀ : Matrix (Fin n_out) (Fin (d * G)) ℝ) (X : Fin N → Fin d → ℝ)
    (hN : 0 < N) (hd : 0 < d) (hG : 0 < G) :
    (∀ (ε : ℝ) (T : (Fin n_out → ℝ) → β) (f : (Fin d → ℝ) → β),
      f = T ∘ layerOp c ε W₀ → ∀ x x', layerOp c ε W₀ x = layerOp c ε W₀ x' → f x = f x') ∧
    (∀ (ε : ℝ) (x x' : Fin d → ℝ),
      stackedFeature c ε x = stackedFeature c ε x' →
        (∀ z : Fin d → ℝ, firstLayerKernel c ε x z = firstLayerKernel c ε x' z) ∧
        (∀ (W : Matrix (Fin n_out) (Fin (d * G)) ℝ) (T : (Fin n_out → ℝ) → β),
          T (layerOp c ε W x) = T (layerOp c ε W x'))) ∧
    ((∀ x : Fin d → ℝ, Tendsto (fun ε ↦ stackedFeature c ε x) atTop (𝓝 (fun _ ↦ (1 : ℝ)))) ∧
      Tendsto (fun ε ↦ firstLayerFeatureMatrix c ε X) atTop
        (𝓝 (Matrix.of fun (_ : Fin N) (_ : Fin (d * G)) ↦ (1 : ℝ))) ∧
      Tendsto (fun ε ↦ empiricalKernelMatrix c ε X) atTop
        (𝓝 (((d * G : ℝ)) • Matrix.of fun (_ _ : Fin N) ↦ (1 : ℝ))) ∧
      (((d * G : ℝ) • Matrix.of (fun (_ _ : Fin N) ↦ (1 : ℝ)))).rank = 1 ∧
      ∀ x : Fin d → ℝ,
        Tendsto (fun ε ↦ layerOp c ε W₀ x) atTop (𝓝 (W₀ *ᵥ fun _ ↦ (1 : ℝ)))) := by
  refine ⟨fun ε T f hf x x' hGeq ↦ first_layer_bottleneck_part_i hf hGeq,
    fun ε x x' hΦ ↦ first_layer_bottleneck_part_ii c ε hΦ,
    fun x ↦ tendsto_stackedFeature_atTop c x,
    tendsto_firstLayerFeatureMatrix_atTop c X,
    tendsto_empiricalKernelMatrix_atTop c X,
    rank_empiricalKernelMatrix_limit hN hd hG,
    fun x ↦ tendsto_firstHidden_atTop c W₀ x⟩

/-! ### Section 4.7: Large-Scale Collapse for Centerwise Variable Scales -/

/-- Variable-scale large-scale collapse (Section 4.7, `eq:variable_gaussian_feature_map`): if
every centerwise scale `ε_g` diverges to `+∞` along a filter `F`, then the variable-scale
Gaussian feature vector `φ_E(t)` converges to the all-ones vector `1_G`. -/
theorem tendsto_variableGaussianFeature_atTop {G : ℕ} {α : Type*} {F : Filter α}
    (c : Fin G → ℝ) (ε : α → Fin G → ℝ) (t : ℝ)
    (hε : ∀ g : Fin G, Tendsto (fun a ↦ ε a g) F atTop) :
    Tendsto (fun a ↦ variableGaussianFeature c (ε a) t) F (𝓝 (fun _ ↦ (1 : ℝ))) := by
  rw [tendsto_pi_nhds]
  intro g
  simpa [variableGaussianFeature_apply] using
    tendsto_exp_neg_sq_div_sq_atTop (hε g) (t - c g)

/-! ### Non-Vacuity Witness -/

/-- Concrete `G = 4`, `d = 2`, `N = 3` instantiation of `proposition_first_layer_bottleneck`
using uniform centers on `[0, 1]`, a `3 × 8` first-layer weight matrix, and three sample points
in `[0, 1]^2`. -/
theorem proposition_first_layer_bottleneck_nonvacuous :
    let c : Fin 4 → ℝ := uniformCenters 4
    let W₀ : Matrix (Fin 3) (Fin (2 * 4)) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let X : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1 / 2, 1 / 2], ![1, 1]]
    (((2 * 4 : ℝ) • Matrix.of (fun (_ _ : Fin 3) ↦ (1 : ℝ)))).rank = 1 ∧
    Tendsto (fun ε ↦ empiricalKernelMatrix c ε X) atTop
      (𝓝 (((2 * 4 : ℝ)) • Matrix.of fun (_ _ : Fin 3) ↦ (1 : ℝ))) ∧
    ∀ x : Fin 2 → ℝ,
      Tendsto (fun ε ↦ layerOp c ε W₀ x) atTop (𝓝 (W₀ *ᵥ fun _ ↦ (1 : ℝ))) := by
  intro c W₀ X
  have h := proposition_first_layer_bottleneck (β := Fin 1 → ℝ) c W₀ X
    (by omega) (by omega) (by omega)
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

end Papers.arxiv_2604_21174

end
