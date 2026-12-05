module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theophilus Amaefuna, Hitesh Vaidya,
   Anshuman Chhabra, Ankur Mali, "Curvature-Weighted Capacity Allocation: A Minimum Description
   Length Framework for Layer-Adaptive Large Language Model Optimization", arXiv:2603.00910
   (v3), https://arxiv.org/abs/2603.00910. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Embedding.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Core Definitions for Curvature-Adjusted Layer Gain and MDL Objectives

Foundational definitions and basic algebraic identities for Minimum Description Length (MDL)
codelength, empirical risk, coordinate-selection matrices, layer parameter
partitions, layer-restricted gradients and Hessians, Tikhonov surrogates, quadratic layer models,
regularized Newton steps, and curvature-adjusted layer gain (`arXiv:2603.00910v3`,
`camera_ready.tex`, Sections 2–2.2).
-/

public section

open Matrix Set

namespace Papers.arxiv_2603_00910

section MDLAndEmpiricalRisk

/-- Total Minimum Description Length (MDL) codelength
$\mathrm{Cl}(D) = \mathrm{Cl}(\theta) + \mathrm{Cl}(D \mid \theta)$. -/
@[expose]
def mdlTotalCodelength (clModel clData : ℝ) : ℝ :=
  clModel + clData

@[grind =]
lemma mdlTotalCodelength_def (clModel clData : ℝ) :
    mdlTotalCodelength clModel clData = clModel + clData := rfl

/-- Minimizing total MDL codelength `mdlTotalCodelength c₀ (f y)` with constant baseline `c₀`
over a decision set `S` is equivalent to minimizing `f y` over `S`. -/
lemma isMinOn_mdlTotalCodelength_iff {α : Type*} (f : α → ℝ) (c₀ : ℝ) (S : Set α) (x : α) :
    IsMinOn (fun y ↦ mdlTotalCodelength c₀ (f y)) S x ↔ IsMinOn f S x := by
  simp [IsMinOn, IsMinFilter, mdlTotalCodelength]

/-- Empirical risk over a finite sample set `s : Finset ι` for per-sample loss `loss : ι → Θ → ℝ`
and parameter vector `θ : Θ` (intended for nonempty sample sets `s.Nonempty`). -/
@[expose]
noncomputable def empiricalRisk {ι Θ : Type*} (loss : ι → Θ → ℝ) (s : Finset ι) (θ : Θ) : ℝ :=
  (1 / (s.card : ℝ)) * ∑ i ∈ s, loss i θ

lemma empiricalRisk_def {ι Θ : Type*} (loss : ι → Θ → ℝ) (s : Finset ι) (θ : Θ) :
    empiricalRisk loss s θ = (1 / (s.card : ℝ)) * ∑ i ∈ s, loss i θ := rfl

@[simp, grind =]
lemma empiricalRisk_singleton {ι Θ : Type*} (loss : ι → Θ → ℝ) (i : ι) (θ : Θ) :
    empiricalRisk loss {i} θ = loss i θ := by simp [empiricalRisk]

end MDLAndEmpiricalRisk

section CoordSelect

/-- Coordinate-selection matrix `E_k : Matrix (Fin p_k) (Fin p) ℝ` induced by an injective
coordinate embedding `ι : Fin p_k ↪ Fin p`, with `(E_k) r c = 1` if `ι r = c` and `0` otherwise. -/
@[expose]
def coordSelectMatrix {p_k p : ℕ} (ι : Fin p_k ↪ Fin p) : Matrix (Fin p_k) (Fin p) ℝ :=
  Matrix.of fun r c ↦ if ι r = c then (1 : ℝ) else 0

lemma coordSelectMatrix_def {p_k p : ℕ} (ι : Fin p_k ↪ Fin p) :
    coordSelectMatrix ι = Matrix.of fun r c ↦ if ι r = c then (1 : ℝ) else 0 := rfl

@[grind =]
lemma coordSelectMatrix_apply {p_k p : ℕ} (ι : Fin p_k ↪ Fin p) (r : Fin p_k) (c : Fin p) :
    coordSelectMatrix ι r c = if ι r = c then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma coordSelectMatrix_mulVec_apply {p_k p : ℕ} (ι : Fin p_k ↪ Fin p) (v : Fin p → ℝ)
    (r : Fin p_k) : (coordSelectMatrix ι *ᵥ v) r = v (ι r) := by
  simp [Matrix.mulVec, dotProduct, coordSelectMatrix]

lemma coordSelectMatrix_mulVec {p_k p : ℕ} (ι : Fin p_k ↪ Fin p) (v : Fin p → ℝ) :
    coordSelectMatrix ι *ᵥ v = v ∘ ι := by ext r; simp

@[simp, grind =]
lemma transpose_coordSelectMatrix_mulVec_apply {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    (d : Fin p_k → ℝ) (r : Fin p_k) : ((coordSelectMatrix ι)ᵀ *ᵥ d) (ι r) = d r := by
  simp [Matrix.mulVec, dotProduct, coordSelectMatrix, ι.injective.eq_iff]

@[simp, grind =]
theorem coordSelectMatrix_mul_transpose_eq_one {p_k p : ℕ} (ι : Fin p_k ↪ Fin p) :
    coordSelectMatrix ι * (coordSelectMatrix ι)ᵀ = 1 := by
  ext r₁ r₂
  simp [Matrix.mul_apply, coordSelectMatrix, Matrix.one_apply, ι.injective.eq_iff, eq_comm]

@[grind =]
lemma coordSelectMatrix_mulVec_transpose_mulVec {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    (d : Fin p_k → ℝ) : coordSelectMatrix ι *ᵥ ((coordSelectMatrix ι)ᵀ *ᵥ d) = d := by
  rw [Matrix.mulVec_mulVec, coordSelectMatrix_mul_transpose_eq_one, Matrix.one_mulVec]

/-- A partition of `p` parameter coordinates into `K` disjoint layer blocks of dimensions
`blockDim k`, represented by an equivalence `Fin p ≃ Σ k : Fin K, Fin (blockDim k)`. -/
structure LayerPartition (p K : ℕ) where
  /-- Parameter dimension `p_k` of layer `k : Fin K`. -/
  blockDim : Fin K → ℕ
  /-- Coordinate equivalence decomposing global parameter indices into `(layer, localIndex)`. -/
  equiv : Fin p ≃ Σ k : Fin K, Fin (blockDim k)

/-- Coordinate embedding `Fin (P.blockDim k) ↪ Fin p` for layer `k` of a `LayerPartition`. -/
@[expose]
def LayerPartition.embedding {p K : ℕ} (P : LayerPartition p K) (k : Fin K) :
    Fin (P.blockDim k) ↪ Fin p where
  toFun r := P.equiv.symm ⟨k, r⟩
  inj' _ _ h := eq_of_heq (Sigma.ext_iff.mp (P.equiv.symm.injective h)).2

@[grind =]
lemma LayerPartition.embedding_apply {p K : ℕ} (P : LayerPartition p K) (k : Fin K)
    (r : Fin (P.blockDim k)) : P.embedding k r = P.equiv.symm ⟨k, r⟩ := rfl

/-- Coordinate-selection matrix `E_k` for layer `k` of a `LayerPartition`. -/
@[expose]
def LayerPartition.selectMatrix {p K : ℕ} (P : LayerPartition p K) (k : Fin K) :
    Matrix (Fin (P.blockDim k)) (Fin p) ℝ :=
  coordSelectMatrix (P.embedding k)

lemma LayerPartition.selectMatrix_def {p K : ℕ} (P : LayerPartition p K) (k : Fin K) :
    P.selectMatrix k = coordSelectMatrix (P.embedding k) := rfl

/-- Canonical two-layer block partition `Fin (p₁ + p₂) ≃ Σ k : Fin 2, Fin (blockDim k)`. -/
abbrev LayerPartition.ofTwo (p₁ p₂ : ℕ) : LayerPartition (p₁ + p₂) 2 where
  blockDim k := if k = 0 then p₁ else p₂
  equiv :=
    let eSum : Fin p₁ ⊕ Fin p₂ ≃ Σ k : Fin 2, Fin (if k = 0 then p₁ else p₂) :=
      { toFun := Sum.elim (fun r ↦ ⟨0, r⟩) (fun r ↦ ⟨1, r⟩)
        invFun := fun ⟨k, r⟩ ↦
          if hk : k = 0 then Sum.inl (r.cast (by simp [hk]))
          else Sum.inr (r.cast (by simp [hk]))
        left_inv := fun x ↦ by rcases x with r | r <;> rfl
        right_inv := fun ⟨k, r⟩ ↦ by fin_cases k <;> rfl }
    finSumFinEquiv.symm.trans eSum

/-- Canonical `K`-layer block partition built from layer dimensions `blockDim : Fin K → ℕ`
summing to `p`. -/
abbrev LayerPartition.ofBlockDim {p K : ℕ} (blockDim : Fin K → ℕ)
    (hsum : ∑ k, blockDim k = p) : LayerPartition p K where
  blockDim := blockDim
  equiv := (finSigmaFinEquiv.trans (Fin.castOrderIso hsum).toEquiv).symm

lemma LayerPartition.ofBlockDim_blockDim {p K : ℕ} (blockDim : Fin K → ℕ)
    (hsum : ∑ k, blockDim k = p) :
    (LayerPartition.ofBlockDim blockDim hsum).blockDim = blockDim := rfl

end CoordSelect

section LayerGain

/-- Layer-restricted gradient `g_k = E_k *ᵥ g`. -/
@[expose]
def layerGrad {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ) (g : Fin p → ℝ) : Fin p_k → ℝ :=
  E_k *ᵥ g

lemma layerGrad_def {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ) (g : Fin p → ℝ) :
    layerGrad E_k g = E_k *ᵥ g := rfl

@[simp, grind =] lemma layerGrad_zero {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ) :
    layerGrad E_k 0 = 0 := by simp [layerGrad]

@[simp, grind =]
lemma layerGrad_coordSelectMatrix_apply {p_k p : ℕ} (ι : Fin p_k ↪ Fin p) (g : Fin p → ℝ)
    (r : Fin p_k) : layerGrad (coordSelectMatrix ι) g r = g (ι r) := by simp [layerGrad]

/-- Layer-restricted Hessian block `H_kk = E_k * H * E_kᵀ`. -/
@[expose]
def layerHessian {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ) (H : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p_k) (Fin p_k) ℝ :=
  E_k * H * E_kᵀ

lemma layerHessian_def {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) : layerHessian E_k H = E_k * H * E_kᵀ := rfl

@[simp, grind =] lemma layerHessian_zero {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ) :
    layerHessian E_k 0 = 0 := by simp [layerHessian]

/-- Tikhonov-regularized Hessian surrogate `H_tilde = H_kk + τ • 1`. -/
@[expose]
def tikhonovSurrogate {p_k : ℕ} (H_kk : Matrix (Fin p_k) (Fin p_k) ℝ) (τ : ℝ) :
    Matrix (Fin p_k) (Fin p_k) ℝ :=
  H_kk + τ • 1

lemma tikhonovSurrogate_def {p_k : ℕ} (H_kk : Matrix (Fin p_k) (Fin p_k) ℝ) (τ : ℝ) :
    tikhonovSurrogate H_kk τ = H_kk + τ • 1 := rfl

@[simp, grind =] lemma tikhonovSurrogate_zero_reg {p_k : ℕ} (H_kk : Matrix (Fin p_k) (Fin p_k) ℝ) :
    tikhonovSurrogate H_kk 0 = H_kk := by simp [tikhonovSurrogate]

@[simp, grind =] lemma tikhonovSurrogate_zero_mat {p_k : ℕ} (τ : ℝ) :
    tikhonovSurrogate (0 : Matrix (Fin p_k) (Fin p_k) ℝ) τ = τ • 1 := by simp [tikhonovSurrogate]

/-- Unregularized layer-restricted quadratic model
`Q_k(d) = g_k ⬝ᵥ d + (1 / 2) * (d ⬝ᵥ (H_kk *ᵥ d))`. -/
@[expose]
noncomputable def layerQuadModel {p_k : ℕ} (g_k : Fin p_k → ℝ)
    (H_kk : Matrix (Fin p_k) (Fin p_k) ℝ) (d : Fin p_k → ℝ) : ℝ :=
  dotProduct g_k d + (1 / 2 : ℝ) * dotProduct d (H_kk *ᵥ d)

lemma layerQuadModel_def {p_k : ℕ} (g_k : Fin p_k → ℝ) (H_kk : Matrix (Fin p_k) (Fin p_k) ℝ)
    (d : Fin p_k → ℝ) :
    layerQuadModel g_k H_kk d = dotProduct g_k d + (1 / 2 : ℝ) * dotProduct d (H_kk *ᵥ d) := rfl

@[simp, grind =]
lemma layerQuadModel_zero {p_k : ℕ} (g_k : Fin p_k → ℝ) (H_kk : Matrix (Fin p_k) (Fin p_k) ℝ) :
    layerQuadModel g_k H_kk 0 = 0 := by simp [layerQuadModel]

/-- Regularized layer-restricted quadratic surrogate
`Q_tilde_k(d) = g_k ⬝ᵥ d + (1 / 2) * (d ⬝ᵥ (H_tilde *ᵥ d))`. -/
@[expose]
noncomputable def regLayerQuadModel {p_k : ℕ} (g_k : Fin p_k → ℝ)
    (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ) (d : Fin p_k → ℝ) : ℝ :=
  dotProduct g_k d + (1 / 2 : ℝ) * dotProduct d (H_tilde *ᵥ d)

lemma regLayerQuadModel_def {p_k : ℕ} (g_k : Fin p_k → ℝ)
    (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ) (d : Fin p_k → ℝ) :
    regLayerQuadModel g_k H_tilde d =
      dotProduct g_k d + (1 / 2 : ℝ) * dotProduct d (H_tilde *ᵥ d) := rfl

@[simp, grind =] lemma regLayerQuadModel_zero {p_k : ℕ} (g_k : Fin p_k → ℝ)
    (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ) : regLayerQuadModel g_k H_tilde 0 = 0 := by
  simp [regLayerQuadModel]

/-- Regularized layer-restricted Newton step `d_k⋆ = -(H_tilde⁻¹ *ᵥ g_k)`. -/
@[expose]
noncomputable def regLayerStep {p_k : ℕ} (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ)
    (g_k : Fin p_k → ℝ) : Fin p_k → ℝ :=
  -(H_tilde⁻¹ *ᵥ g_k)

lemma regLayerStep_def {p_k : ℕ} (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ) (g_k : Fin p_k → ℝ) :
    regLayerStep H_tilde g_k = -(H_tilde⁻¹ *ᵥ g_k) := rfl

@[simp, grind =] lemma regLayerStep_zero_grad {p_k : ℕ} (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ) :
    regLayerStep H_tilde 0 = 0 := by simp [regLayerStep]

/-- Curvature-adjusted layer gain `ζ_k² = g_k ⬝ᵥ (H_tilde⁻¹ *ᵥ g_k)`. -/
@[expose]
noncomputable def layerGain {p_k : ℕ} (g_k : Fin p_k → ℝ)
    (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ) : ℝ :=
  dotProduct g_k (H_tilde⁻¹ *ᵥ g_k)

lemma layerGain_def {p_k : ℕ} (g_k : Fin p_k → ℝ) (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ) :
    layerGain g_k H_tilde = dotProduct g_k (H_tilde⁻¹ *ᵥ g_k) := rfl

@[simp, grind =] lemma layerGain_zero_grad {p_k : ℕ} (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ) :
    layerGain 0 H_tilde = 0 := by simp [layerGain]

end LayerGain

end Papers.arxiv_2603_00910
