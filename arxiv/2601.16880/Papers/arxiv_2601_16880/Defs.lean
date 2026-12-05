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

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Feedforward Network Decomposition, Parameter Norms, and Margins

This module formalizes Section 2 (`background.tex`) and the constrained target-reassignment setup
of Section 3.1 (`res1.tex`) from Bethan Evans and Jared Tanner, *Theory of Minimal Weight
Perturbations in Deep Networks and its Applications for Low-Rank Activated Backdoor Attacks*
(`arXiv:2601.16880v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_16880.entrywiseAct`, `relu`, `leakyRelu`: entrywise matrix activation and
  standard piecewise-linear nonlinearities.
* `Papers.arxiv_2601_16880.LayerWeights`: weight family `θ = {W_l}_{l=1}^M` of an `M`-layer
  zero-bias feedforward network with width profile `dims : ℕ → ℕ` (`d_0 = dims 0`,
  `c = dims M`).
* `Papers.arxiv_2601_16880.upstreamMap`, `downstreamMap`, `evalBatch`, `evalSample`:
  upstream representation `h_{1:N-1}(X)`, downstream map `h_{N:M}(Z)`, batch logit output
  `h(X; θ)`, single-sample logit output `h(x; θ)`, the factorization theorem
  `evalBatch_eq_downstream_upstream`, and the single-sample bridge `evalSample_eq_toANNChain`
  to `NeuralNetwork.ANNChain.realize`.
* `Papers.arxiv_2601_16880.flattenWeightsLp`, `weightNormLp`,
  `weightNormLp_two_singleLayerDelta`: flattened parameter `ℓ_p` norm `‖Δθ‖_p` and the
  single-layer Euclidean/Frobenius identity `‖Δθ‖_2 = ‖ΔW_N‖_F`.
* `Papers.arxiv_2601_16880.logitMargin`, `outputMargin`, `classDiffVec`: classification
  margin `γ(x; θ) = h(x; θ)_t - max_{i ≠ t} h(x; θ)_i` and runner-up basis-difference
  identities.
* `Papers.arxiv_2601_16880.IsLocalInverseOn`, `preimageDiff`, `IsSelectiveClassTarget`:
  local inverse branches, layer-`N` pre-image difference `Δh_{N:M}^{-1}(Ỹ, Y; θ)`, and
  subset-restricted class-reassignment targets.

## Source correspondence

* Model (`\label{model}`, `background.tex:5-45`): `LayerWeights`, `upstreamMap`,
  `downstreamMap`, `evalBatch`, `evalBatch_eq_downstream_upstream`.
* Parameter perturbation `ℓ_p` norm (`background.tex:98-106`): `flattenWeightsLp`,
  `weightNormLp`, `weightNormLp_two_singleLayerDelta`.
* Definition (Output logit margin, `background.tex:130-149`): `logitMargin`, `outputMargin`,
  `classDiffVec`, `exists_runnerUp_logitMargin`, `logitMargin_pos_iff`, `logitMargin_neg_iff`.
* Definition (Layer-`N` pre-image difference, `background.tex:151-159`): `IsLocalInverseOn`,
  `preimageDiff`.
* Selective target output specification (`res1.tex:44-64`): `IsSelectiveClassTarget`.
-/

public section

namespace Papers.arxiv_2601_16880

open scoped ENNReal Matrix

/-! ### 1. Entrywise Activations and Single-Column Sample Embedding -/

/-- Entrywise application of a scalar activation `σ : ℝ → ℝ` to a real matrix `A`. -/
def entrywiseAct {m n : Type*} (σ : ℝ → ℝ) (A : Matrix m n ℝ) : Matrix m n ℝ :=
  A.map σ

theorem entrywiseAct_def {m n : Type*} (σ : ℝ → ℝ) (A : Matrix m n ℝ) :
    entrywiseAct σ A = A.map σ := by rfl

@[simp, grind =]
theorem entrywiseAct_apply {m n : Type*} (σ : ℝ → ℝ) (A : Matrix m n ℝ) (i : m) (j : n) :
    entrywiseAct σ A i j = σ (A i j) := by rfl

@[simp, grind =]
theorem entrywiseAct_id {m n : Type*} (A : Matrix m n ℝ) :
    entrywiseAct id A = A := by
  ext i j
  rfl

theorem entrywiseAct_comp {m n : Type*} (τ σ : ℝ → ℝ) (A : Matrix m n ℝ) :
    entrywiseAct (τ ∘ σ) A = entrywiseAct τ (entrywiseAct σ A) := by
  ext i j
  rfl

/-- Embed a single sample vector `x : m → ℝ` as a single-column matrix `m × Fin 1` (`s = 1`,
`background.tex:48`). -/
def sampleCol {m : Type*} (x : m → ℝ) : Matrix m (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ x i

theorem sampleCol_def {m : Type*} (x : m → ℝ) :
    sampleCol x = Matrix.of fun i _ ↦ x i := by rfl

@[simp, grind =]
theorem sampleCol_apply {m : Type*} (x : m → ℝ) (i : m) (j : Fin 1) :
    sampleCol x i j = x i := by rfl

@[simp, grind =]
theorem entrywiseAct_sampleCol {m : Type*} (σ : ℝ → ℝ) (x : m → ℝ) :
    entrywiseAct σ (sampleCol x) = sampleCol (fun i ↦ σ (x i)) := by
  ext i j
  rfl

@[simp, grind =]
theorem mul_sampleCol {m n : Type*} [Fintype n] (W : Matrix m n ℝ) (x : n → ℝ) :
    W * sampleCol x = sampleCol (W *ᵥ x) := by
  ext i j
  simp [sampleCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Standard rectified linear unit `ReLU(x) = max(0, x)`. -/
noncomputable def relu (x : ℝ) : ℝ :=
  max 0 x

theorem relu_def (x : ℝ) : relu x = max 0 x := by rfl

@[simp]
theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x :=
  max_eq_right hx

@[simp]
theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 :=
  max_eq_left hx

/-- Leaky rectified linear unit `LeakyReLU_α(x) = max(α x, x)` (`experiment_multi.tex:7`). -/
noncomputable def leakyRelu (α x : ℝ) : ℝ :=
  max (α * x) x

theorem leakyRelu_def (α x : ℝ) : leakyRelu α x = max (α * x) x := by rfl

/-! ### 2. Feedforward Network Layer Weights and Factorization (Model 2.1) -/

/-- Weight family `θ = {W_l}_{l=1}^M` of an `M`-layer feedforward network with layer-width
profile `dims : ℕ → ℕ`, where `dims 0` is the input dimension `d` and `dims M` is the output
class dimension `c` (`background.tex:5-11`). -/
abbrev LayerWeights (M : ℕ) (dims : ℕ → ℕ) : Type :=
  (l : Fin M) → Matrix (Fin (dims (l.1 + 1))) (Fin (dims l.1)) ℝ

section LayerPerturb

variable {M : ℕ} {dims : ℕ → ℕ}

/-- Parameter perturbation supported solely on layer `N`, equal to `ΔW` at layer `N` and `0` on
all other layers. -/
def singleLayerDelta (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ) :
    LayerWeights M dims :=
  fun l ↦ if h : l = N then h ▸ ΔW else 0

theorem singleLayerDelta_def (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ) (l : Fin M) :
    singleLayerDelta N ΔW l = if h : l = N then h ▸ ΔW else 0 := by rfl

@[simp, grind =]
theorem singleLayerDelta_self (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ) :
    singleLayerDelta N ΔW N = ΔW := by
  simp [singleLayerDelta]

theorem singleLayerDelta_of_ne {N l : Fin M} (hl : l ≠ N)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ) :
    singleLayerDelta N ΔW l = 0 := by
  simp [singleLayerDelta, hl]

@[simp, grind =]
theorem singleLayerDelta_zero (N : Fin M) :
    singleLayerDelta (M := M) (dims := dims) N 0 = 0 := by
  funext l
  by_cases h : l = N
  · subst h; simp
  · simp [singleLayerDelta_of_ne h]

theorem singleLayerDelta_add (N : Fin M)
    (A B : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ) :
    singleLayerDelta (M := M) (dims := dims) N (A + B) =
      singleLayerDelta N A + singleLayerDelta N B := by
  funext l
  by_cases h : l = N
  · subst h; simp
  · simp [singleLayerDelta_of_ne h]

/-- Perturb layer `N` of `θ` by adding `ΔW` (`W̃_N := W_N + ΔW_N`, keeping `W_l` fixed for
`l ≠ N`). -/
noncomputable def perturbLayer (θ : LayerWeights M dims) (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ) :
    LayerWeights M dims :=
  θ + singleLayerDelta N ΔW

theorem perturbLayer_def (θ : LayerWeights M dims) (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ) :
    perturbLayer θ N ΔW = θ + singleLayerDelta N ΔW := by rfl

@[simp, grind =]
theorem perturbLayer_sub_self (θ : LayerWeights M dims) (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ) :
    perturbLayer θ N ΔW - θ = singleLayerDelta N ΔW := by
  rw [perturbLayer]
  exact add_sub_cancel_left θ (singleLayerDelta N ΔW)

@[simp, grind =]
theorem perturbLayer_self (θ : LayerWeights M dims) (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ) :
    perturbLayer θ N ΔW N = θ N + ΔW := by
  simp [perturbLayer]

theorem perturbLayer_of_ne (θ : LayerWeights M dims) {N l : Fin M}
    (hl : l ≠ N) (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ) :
    perturbLayer θ N ΔW l = θ l := by
  simp [perturbLayer, singleLayerDelta_of_ne hl]

@[simp, grind =]
theorem perturbLayer_zero (θ : LayerWeights M dims) (N : Fin M) :
    perturbLayer θ N 0 = θ := by
  simp [perturbLayer]

end LayerPerturb

section LayerDecomposition

variable {M s : ℕ} {dims : ℕ → ℕ}

private noncomputable def upstreamAux (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ) :
    (k : ℕ) → (hk : k ≤ M) → Matrix (Fin (dims k)) (Fin s) ℝ
  | 0, _ => X
  | k + 1, hk =>
      entrywiseAct σ (θ ⟨k, hk⟩ * upstreamAux θ σ X k (Nat.le_of_succ_le hk))

private theorem upstreamAux_congr {θ₁ θ₂ : LayerWeights M dims} (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ M),
      (∀ l : Fin M, l.1 < k → θ₁ l = θ₂ l) →
      upstreamAux θ₁ σ X k hk = upstreamAux θ₂ σ X k hk
  | 0, _, _ => rfl
  | k + 1, hk, hEq => by
      have ih := upstreamAux_congr σ X k (Nat.le_of_succ_le hk) fun l hl ↦
        hEq l (Nat.lt_succ_of_lt hl)
      have hw := hEq ⟨k, hk⟩ (Nat.lt_succ_self k)
      simp only [upstreamAux, hw, ih]

/-- Upstream map `h_{1:N-1}(X) := Z_{N-1} ∈ ℝ^{d_{N-1} × s}` before the `N`-th weight matrix
(`background.tex:30-35`, 0-indexed by `N : Fin M`). -/
noncomputable def upstreamMap (θ : LayerWeights M dims) (σ : ℝ → ℝ) (N : Fin M)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ) :
    Matrix (Fin (dims N.1)) (Fin s) ℝ :=
  upstreamAux θ σ X N.1 (Nat.le_of_lt N.2)

@[simp, grind =]
theorem upstreamMap_zero (hM : 0 < M) (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ) :
    upstreamMap θ σ ⟨0, hM⟩ X = X := by rfl

theorem upstreamMap_succ {k : ℕ} (hk : k + 1 < M) (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ) :
    upstreamMap θ σ ⟨k + 1, hk⟩ X =
      entrywiseAct σ (θ ⟨k, Nat.lt_of_succ_lt hk⟩ *
        upstreamMap θ σ ⟨k, Nat.lt_of_succ_lt hk⟩ X) := by rfl

theorem upstreamMap_congr_of_lt {θ₁ θ₂ : LayerWeights M dims} (σ : ℝ → ℝ) (N : Fin M)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (h : ∀ l : Fin M, l.1 < N.1 → θ₁ l = θ₂ l) :
    upstreamMap θ₁ σ N X = upstreamMap θ₂ σ N X :=
  upstreamAux_congr σ X N.1 (Nat.le_of_lt N.2) h

@[simp, grind =]
theorem upstreamMap_perturbLayer_self (θ : LayerWeights M dims) (σ : ℝ → ℝ) (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ) :
    upstreamMap (perturbLayer θ N ΔW) σ N X = upstreamMap θ σ N X :=
  upstreamMap_congr_of_lt σ N X fun _ hl ↦
    perturbLayer_of_ne θ (Fin.ne_of_lt hl) ΔW

private noncomputable def downstreamAux (θ : LayerWeights M dims) (σ : ℝ → ℝ) :
    (rem k : ℕ) → (hrem : k + rem = M) →
    Matrix (Fin (dims k)) (Fin s) ℝ → Matrix (Fin (dims M)) (Fin s) ℝ
  | 0, k, hrem, Z =>
      have hk : k = M := by omega
      hk ▸ Z
  | rem + 1, k, hrem, Z =>
      have hklt : k < M := by omega
      have hrem' : (k + 1) + rem = M := by omega
      downstreamAux θ σ rem (k + 1) hrem' (θ ⟨k, hklt⟩ * entrywiseAct σ Z)

private theorem downstreamAux_congr {θ₁ θ₂ : LayerWeights M dims} (σ : ℝ → ℝ) :
    ∀ (rem k : ℕ) (hrem : k + rem = M) (Z : Matrix (Fin (dims k)) (Fin s) ℝ),
      (∀ l : Fin M, k ≤ l.1 → θ₁ l = θ₂ l) →
      downstreamAux θ₁ σ rem k hrem Z = downstreamAux θ₂ σ rem k hrem Z
  | 0, _, _, _, _ => rfl
  | rem + 1, k, hrem, Z, hEq => by
      have hklt : k < M := by omega
      have hw := hEq ⟨k, hklt⟩ le_rfl
      simp only [downstreamAux, hw]
      exact downstreamAux_congr σ rem (k + 1) (by omega) _ fun l hl ↦
        hEq l (Nat.le_of_succ_le hl)

private theorem downstreamAux_rem_congr (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    {r₁ r₂ k : ℕ} (hr : r₁ = r₂) (h₁ : k + r₁ = M) (Z : Matrix (Fin (dims k)) (Fin s) ℝ) :
    downstreamAux θ σ r₁ k h₁ Z = downstreamAux θ σ r₂ k (hr ▸ h₁) Z := by
  subst hr
  rfl

/-- Downstream map `h_{N:M}(Z) ∈ ℝ^{c × s}` after the `N`-th weight matrix, equal to `Z` when
`N` is the final layer (`N.1 + 1 = M`) and `W_M σ(⋯ σ(W_{N+1} σ(Z))⋯)` for `N.1 + 1 < M`
(`background.tex:36-40`). -/
noncomputable def downstreamMap (θ : LayerWeights M dims) (σ : ℝ → ℝ) (N : Fin M)
    (Z : Matrix (Fin (dims (N.1 + 1))) (Fin s) ℝ) :
    Matrix (Fin (dims M)) (Fin s) ℝ :=
  downstreamAux θ σ (M - (N.1 + 1)) (N.1 + 1) (by omega) Z

@[simp, grind =]
theorem downstreamMap_last {M' : ℕ} (θ : LayerWeights (M' + 1) dims) (σ : ℝ → ℝ)
    (Z : Matrix (Fin (dims ((Fin.last M').1 + 1))) (Fin s) ℝ) :
    downstreamMap θ σ (Fin.last M') Z = Z := by
  unfold downstreamMap
  have hrem : (M' + 1) - ((Fin.last M').1 + 1) = 0 := by simp
  rw [downstreamAux_rem_congr θ σ hrem]
  rfl

theorem downstreamMap_step (θ : LayerWeights M dims) (σ : ℝ → ℝ) (N : Fin M)
    (hN : N.1 + 1 < M) (Z : Matrix (Fin (dims (N.1 + 1))) (Fin s) ℝ) :
    downstreamMap θ σ N Z =
      downstreamMap θ σ ⟨N.1 + 1, hN⟩ (θ ⟨N.1 + 1, hN⟩ * entrywiseAct σ Z) := by
  unfold downstreamMap
  have hrem : M - (N.1 + 1) = (M - (N.1 + 1 + 1)) + 1 := by omega
  rw [downstreamAux_rem_congr θ σ hrem]
  rfl

theorem downstreamMap_congr_of_gt {θ₁ θ₂ : LayerWeights M dims} (σ : ℝ → ℝ) (N : Fin M)
    (Z : Matrix (Fin (dims (N.1 + 1))) (Fin s) ℝ)
    (h : ∀ l : Fin M, N.1 < l.1 → θ₁ l = θ₂ l) :
    downstreamMap θ₁ σ N Z = downstreamMap θ₂ σ N Z :=
  downstreamAux_congr σ (M - (N.1 + 1)) (N.1 + 1) (by omega) Z fun l hl ↦ h l hl

@[simp, grind =]
theorem downstreamMap_perturbLayer_self (θ : LayerWeights M dims) (σ : ℝ → ℝ) (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ)
    (Z : Matrix (Fin (dims (N.1 + 1))) (Fin s) ℝ) :
    downstreamMap (perturbLayer θ N ΔW) σ N Z = downstreamMap θ σ N Z :=
  downstreamMap_congr_of_gt σ N Z fun _ hl ↦
    perturbLayer_of_ne θ (Fin.ne_of_gt hl) ΔW

/-- Full batch logit output `h(X; θ) := W_M Z_{M-1} ∈ ℝ^{c × s}` of an `M`-layer feedforward
network (`background.tex:25-26`). -/
noncomputable def evalBatch [NeZero M] (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ) :
    Matrix (Fin (dims M)) (Fin s) ℝ :=
  let lastIdx : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
  have hlast : lastIdx.1 + 1 = M := Nat.sub_add_cancel NeZero.one_le
  hlast ▸ (θ lastIdx * upstreamMap θ σ lastIdx X)

/-- Layerwise factorization `h(X; θ) = h_{N:M}(W_N h_{1:N-1}(X))` at any layer `N` of Model 2.1
(`background.tex:41-44`). -/
theorem evalBatch_eq_downstream_upstream [NeZero M] (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (N : Fin M) (X : Matrix (Fin (dims 0)) (Fin s) ℝ) :
    evalBatch θ σ X = downstreamMap θ σ N (θ N * upstreamMap θ σ N X) := by
  obtain ⟨k, hk⟩ := N
  suffices ∀ j (hj : j < M),
      downstreamMap θ σ ⟨j, hj⟩ (θ ⟨j, hj⟩ * upstreamMap θ σ ⟨j, hj⟩ X) =
        evalBatch θ σ X from (this k hk).symm
  intro j hj
  induction hrem : M - 1 - j generalizing j with
  | zero =>
      have hjEq : j = M - 1 := by omega
      subst hjEq
      unfold evalBatch downstreamMap
      have hsub : M - ((M - 1) + 1) = 0 := by omega
      rw [downstreamAux_rem_congr θ σ hsub]
      rfl
  | succ d ih =>
      have hj1 : j + 1 < M := by omega
      rw [downstreamMap_step θ σ ⟨j, hj⟩ hj1]
      exact ih (j + 1) hj1 (by omega)

/-- Perturbed-layer factorization `h(X; θ + Δ_N) = h_{N:M}((W_N + ΔW_N) h_{1:N-1}(X))` when only
the `N`-th weight matrix is modified (`res1.tex:134-137`). -/
theorem evalBatch_perturbLayer [NeZero M] (θ : LayerWeights M dims) (σ : ℝ → ℝ) (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ) :
    evalBatch (perturbLayer θ N ΔW) σ X =
      downstreamMap θ σ N ((θ N + ΔW) * upstreamMap θ σ N X) := by
  rw [evalBatch_eq_downstream_upstream (perturbLayer θ N ΔW) σ N X,
    downstreamMap_perturbLayer_self, perturbLayer_self, upstreamMap_perturbLayer_self]

/-- Single-sample logit output `y = h(x; θ) ∈ ℝ^c` (`s = 1`, `background.tex:48`). -/
noncomputable def evalSample [NeZero M] (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) : Fin (dims M) → ℝ :=
  fun i ↦ evalBatch θ σ (sampleCol x) i 0

theorem evalSample_def [NeZero M] (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) (i : Fin (dims M)) :
    evalSample θ σ x i = evalBatch θ σ (sampleCol x) i 0 := by rfl

@[simp, grind =]
theorem evalBatch_sampleCol [NeZero M] (θ : LayerWeights M dims) (σ : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) :
    evalBatch θ σ (sampleCol x) = sampleCol (evalSample θ σ x) := by
  ext i j
  fin_cases j
  rfl

private def toANNChainSucc :
    (m : ℕ) → {d : ℕ → ℕ} → LayerWeights (m + 1) d →
    NeuralNetwork.ANNChain (d 0) (d (m + 1))
  | 0, _, θ =>
      NeuralNetwork.ANNChain.single ⟨θ ⟨0, Nat.one_pos⟩, 0⟩
  | m + 1, d, θ =>
      let tailDims : ℕ → ℕ := fun k ↦ d (k + 1)
      let tailWeights : LayerWeights (m + 1) tailDims := fun l ↦ θ l.succ
      NeuralNetwork.ANNChain.cons ⟨θ ⟨0, Nat.succ_pos _⟩, 0⟩
        (toANNChainSucc m tailWeights)

/-- Canonical conversion of `LayerWeights (m + 1) dims` to a zero-bias
`NeuralNetwork.ANNChain` from `PaperLib.NumericalAnalysis.NeuralNetwork.Defs`. -/
def toANNChain {m : ℕ} (θ : LayerWeights (m + 1) dims) :
    NeuralNetwork.ANNChain (dims 0) (dims (m + 1)) :=
  toANNChainSucc m θ

/-- Single-sample evaluation `evalSample θ σ x` agrees with `NeuralNetwork.ANNChain.realize` on
the associated zero-bias `ANNChain`. -/
theorem evalSample_eq_toANNChain {m : ℕ} (θ : LayerWeights (m + 1) dims) (σ : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) :
    evalSample θ σ x = (toANNChain θ).realize σ x := by
  induction m generalizing dims with
  | zero =>
      ext i
      rw [evalSample_def]
      change (θ ⟨0, Nat.one_pos⟩ * sampleCol x) i 0 = _
      simp [toANNChain, toANNChainSucc]
  | succ m ih =>
      let tailDims : ℕ → ℕ := fun k ↦ dims (k + 1)
      let tailWeights : LayerWeights (m + 1) tailDims := fun l ↦ θ l.succ
      let x₁ : Fin (tailDims 0) → ℝ :=
        NeuralNetwork.multidimAct σ ((θ ⟨0, Nat.succ_pos _⟩) *ᵥ x)
      have hup : ∀ (k : ℕ) (hk : k ≤ m + 1),
          upstreamAux θ σ (sampleCol x) (k + 1) (Nat.succ_le_succ hk) =
            upstreamAux tailWeights σ (sampleCol x₁) k hk := by
        intro k hk
        induction k with
        | zero =>
            ext i j
            simp only [upstreamAux, mul_sampleCol, entrywiseAct_sampleCol, sampleCol_apply, x₁,
              NeuralNetwork.multidimAct_apply]
        | succ k' ihk =>
            change entrywiseAct σ
                (θ ⟨k' + 1, _⟩ * upstreamAux θ σ (sampleCol x) (k' + 1) _) =
              entrywiseAct σ
                (tailWeights ⟨k', hk⟩ * upstreamAux tailWeights σ (sampleCol x₁) k' _)
            rw [ihk (Nat.le_of_succ_le hk)]
            rfl
      have heval : evalSample θ σ x = evalSample tailWeights σ x₁ := by
        ext i
        rw [evalSample_def, evalSample_def]
        have hidx := hup m (Nat.le_succ m)
        exact congr_fun (congr_fun
          (congr_arg (tailWeights ⟨m, Nat.lt_succ_self m⟩ * ·) hidx) i) 0
      rw [heval, ih tailWeights x₁]
      simp only [toANNChain, toANNChainSucc, NeuralNetwork.ANNChain.realize_cons,
        NeuralNetwork.AffineLayer.eval_def, add_zero]
      rfl

end LayerDecomposition

/-! ### 3. Flattened Parameter Space and `ℓ_p` Perturbation Norm -/

/-- Flattened parameter coordinate index `(l, i, j)` ranging over all weight matrix entries of an
`M`-layer network. -/
abbrev WeightCoord (M : ℕ) (dims : ℕ → ℕ) : Type :=
  Σ l : Fin M, Fin (dims (l.1 + 1)) × Fin (dims l.1)

/-- Flatten `θ : LayerWeights M dims` into `PiLp p` over `WeightCoord M dims`. -/
def flattenWeightsLp {M : ℕ} {dims : ℕ → ℕ} (p : ℝ≥0∞)
    (θ : LayerWeights M dims) : PiLp p (fun _ : WeightCoord M dims ↦ ℝ) :=
  WithLp.toLp p (fun idx ↦ θ idx.1 idx.2.1 idx.2.2)

@[simp, grind =]
theorem flattenWeightsLp_ofLp_apply {M : ℕ} {dims : ℕ → ℕ} (p : ℝ≥0∞)
    (θ : LayerWeights M dims) (idx : WeightCoord M dims) :
    (flattenWeightsLp p θ).ofLp idx = θ idx.1 idx.2.1 idx.2.2 := by rfl

@[simp]
theorem flattenWeightsLp_zero {M : ℕ} {dims : ℕ → ℕ} (p : ℝ≥0∞) :
    flattenWeightsLp p (0 : LayerWeights M dims) = 0 := by rfl

@[simp]
theorem flattenWeightsLp_add {M : ℕ} {dims : ℕ → ℕ} (p : ℝ≥0∞)
    (θ₁ θ₂ : LayerWeights M dims) :
    flattenWeightsLp p (θ₁ + θ₂) = flattenWeightsLp p θ₁ + flattenWeightsLp p θ₂ := by rfl

@[simp]
theorem flattenWeightsLp_sub {M : ℕ} {dims : ℕ → ℕ} (p : ℝ≥0∞)
    (θ₁ θ₂ : LayerWeights M dims) :
    flattenWeightsLp p (θ₁ - θ₂) = flattenWeightsLp p θ₁ - flattenWeightsLp p θ₂ := by rfl

@[simp]
theorem flattenWeightsLp_neg {M : ℕ} {dims : ℕ → ℕ} (p : ℝ≥0∞)
    (θ : LayerWeights M dims) :
    flattenWeightsLp p (-θ) = -flattenWeightsLp p θ := by rfl

/-- Parameter `ℓ_p` norm `‖Δθ‖_p` defined via the flattened parameter vector in `PiLp`. -/
noncomputable def weightNormLp {M : ℕ} {dims : ℕ → ℕ} (p : ℝ)
    (θ : LayerWeights M dims) : ℝ :=
  ‖flattenWeightsLp (ENNReal.ofReal p) θ‖

theorem weightNormLp_def {M : ℕ} {dims : ℕ → ℕ} (p : ℝ)
    (θ : LayerWeights M dims) :
    weightNormLp p θ = ‖flattenWeightsLp (ENNReal.ofReal p) θ‖ := by rfl

/-- Nonnegativity of `weightNormLp p θ` for `1 ≤ p`. -/
theorem weightNormLp_nonneg {M : ℕ} {dims : ℕ → ℕ} {p : ℝ} (hp : 1 ≤ p)
    (θ : LayerWeights M dims) :
    0 ≤ weightNormLp p θ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [weightNormLp]
  exact norm_nonneg _

@[simp]
theorem weightNormLp_zero {M : ℕ} {dims : ℕ → ℕ} {p : ℝ} (hp : 1 ≤ p) :
    weightNormLp p (0 : LayerWeights M dims) = 0 := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simp [weightNormLp]

@[simp]
theorem weightNormLp_neg {M : ℕ} {dims : ℕ → ℕ} {p : ℝ} (hp : 1 ≤ p)
    (θ : LayerWeights M dims) :
    weightNormLp p (-θ) = weightNormLp p θ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simp [weightNormLp]

/-- Subadditivity of `weightNormLp p` for `1 ≤ p`. -/
theorem weightNormLp_add_le {M : ℕ} {dims : ℕ → ℕ} {p : ℝ} (hp : 1 ≤ p)
    (θ₁ θ₂ : LayerWeights M dims) :
    weightNormLp p (θ₁ + θ₂) ≤ weightNormLp p θ₁ + weightNormLp p θ₂ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa [weightNormLp] using norm_add_le (flattenWeightsLp (ENNReal.ofReal p) θ₁)
    (flattenWeightsLp (ENNReal.ofReal p) θ₂)

/-- Explicit triple-sum formula for `weightNormLp p θ` across layers and matrix entries
(`1 ≤ p`). -/
theorem weightNormLp_eq_sum_rpow {M : ℕ} {dims : ℕ → ℕ} {p : ℝ} (hp : 1 ≤ p)
    (θ : LayerWeights M dims) :
    weightNormLp p θ =
      (∑ l : Fin M, ∑ i : Fin (dims (l.1 + 1)), ∑ j : Fin (dims l.1),
        |θ l i j| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (le_of_lt hp0)
  rw [weightNormLp, PiLp.norm_eq_sum (by rw [htoReal]; exact hp0), htoReal]
  congr 1
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- Single-layer perturbation Euclidean/Frobenius identity `‖Δθ‖_2 = ‖ΔW_N‖_F` when only the
`N`-th weight matrix is perturbed. -/
theorem weightNormLp_two_singleLayerDelta {M : ℕ} {dims : ℕ → ℕ} (N : Fin M)
    (ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    weightNormLp 2 (singleLayerDelta (M := M) (dims := dims) N ΔW) = ‖ΔW‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [weightNormLp_eq_sum_rpow (by norm_num), Matrix.frobenius_norm_def]
  congr 1
  rw [Finset.sum_eq_single N]
  · simp only [singleLayerDelta_self, Real.norm_eq_abs]
  · intro l _ hl
    simp [singleLayerDelta_of_ne hl]
  · intro hN
    exact absurd (Finset.mem_univ N) hN

/-! ### 4. Output Logit Margin, Class-Difference Direction, and Pre-Image Difference -/

/-- Classification margin `γ = y_t - max_{i ≠ t} y_i` of a logit vector `y : Fin c → ℝ` with
respect to true class index `t`. -/
noncomputable def logitMargin {c : ℕ} (y : Fin c → ℝ) (t : Fin c)
    (ht : (Finset.univ.erase t).Nonempty) : ℝ :=
  y t - (Finset.univ.erase t).sup' ht y

theorem logitMargin_def {c : ℕ} (y : Fin c → ℝ) (t : Fin c)
    (ht : (Finset.univ.erase t).Nonempty) :
    logitMargin y t ht = y t - (Finset.univ.erase t).sup' ht y := by rfl

/-- Network output classification margin `γ(x; θ)` on a single sample `x`. -/
noncomputable def outputMargin {M : ℕ} [NeZero M] {dims : ℕ → ℕ}
    (θ : LayerWeights M dims) (σ : ℝ → ℝ) (x : Fin (dims 0) → ℝ)
    (t : Fin (dims M)) (ht : (Finset.univ.erase t).Nonempty) : ℝ :=
  logitMargin (evalSample θ σ x) t ht

theorem outputMargin_def {M : ℕ} [NeZero M] {dims : ℕ → ℕ}
    (θ : LayerWeights M dims) (σ : ℝ → ℝ) (x : Fin (dims 0) → ℝ)
    (t : Fin (dims M)) (ht : (Finset.univ.erase t).Nonempty) :
    outputMargin θ σ x t ht = logitMargin (evalSample θ σ x) t ht := by rfl

/-- Class-difference direction `δ = e_t - e_p ∈ ℝ^c` between classes `t` and `p`. -/
noncomputable def classDiffVec {c : ℕ} (t p : Fin c) : Fin c → ℝ :=
  Pi.single t 1 - Pi.single p 1

theorem classDiffVec_def {c : ℕ} (t p : Fin c) :
    classDiffVec t p = Pi.single t 1 - Pi.single p 1 := by rfl

@[simp, grind =]
theorem classDiffVec_apply {c : ℕ} (t p i : Fin c) :
    classDiffVec t p i = (if i = t then 1 else 0) - (if i = p then 1 else 0) := by
  simp [classDiffVec, Pi.single_apply]

@[simp, grind =]
theorem dotProduct_classDiffVec {c : ℕ} (t p : Fin c) (y : Fin c → ℝ) :
    dotProduct (classDiffVec t p) y = y t - y p := by
  simp [classDiffVec, sub_dotProduct]

@[simp, grind =]
theorem dotProduct_classDiffVec_right {c : ℕ} (y : Fin c → ℝ) (t p : Fin c) :
    dotProduct y (classDiffVec t p) = y t - y p := by
  rw [dotProduct_comm, dotProduct_classDiffVec]

/-- For distinct classes `t ≠ p`, the Euclidean norm of `e_t - e_p` equals `√2`. -/
theorem norm_euclidean_classDiffVec {c : ℕ} {t p : Fin c} (htp : t ≠ p) :
    ‖(WithLp.toLp 2 (classDiffVec t p) : EuclideanSpace ℝ (Fin c))‖ = Real.sqrt 2 := by
  rw [PiLp.norm_eq_of_L2]
  congr 1
  have hsum : ∑ i : Fin c, ‖classDiffVec t p i‖ ^ 2 =
      ∑ i ∈ ({t, p} : Finset (Fin c)), ‖classDiffVec t p i‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [classDiffVec_apply, hi.1, hi.2]
  rw [hsum, Finset.sum_pair htp]
  simp [classDiffVec_apply, htp, htp.symm]
  norm_num

/-- The classification margin `logitMargin y t ht` is bounded above by every pairwise logit gap
`y t - y i` (`i ≠ t`). -/
theorem logitMargin_le_sub {c : ℕ} (y : Fin c → ℝ) {t i : Fin c}
    (ht : (Finset.univ.erase t).Nonempty) (hit : i ≠ t) :
    logitMargin y t ht ≤ y t - y i := by
  unfold logitMargin
  exact sub_le_sub_left (Finset.le_sup' y (Finset.mem_erase.mpr ⟨hit, Finset.mem_univ i⟩)) _

/-- Existence of a runner-up class `p ≠ t` realizing `γ = (e_t - e_p)ᵀ y`. -/
theorem exists_runnerUp_logitMargin {c : ℕ} (y : Fin c → ℝ) (t : Fin c)
    (ht : (Finset.univ.erase t).Nonempty) :
    ∃ p ∈ Finset.univ.erase t, (∀ i ≠ t, y i ≤ y p) ∧
      logitMargin y t ht = dotProduct (classDiffVec t p) y := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup' ht y
  refine ⟨p, hp, fun i hit ↦ ?_, ?_⟩
  · rw [← hmax]
    exact Finset.le_sup' y (Finset.mem_erase.mpr ⟨hit, Finset.mem_univ i⟩)
  · rw [logitMargin, hmax, dotProduct_classDiffVec]

/-- When `p ≠ t` maximizes `y i` over all `i ≠ t`, `logitMargin y t ht = (e_t - e_p)ᵀ y`. -/
theorem logitMargin_eq_dotProduct_classDiffVec {c : ℕ} (y : Fin c → ℝ) {t p : Fin c}
    (ht : (Finset.univ.erase t).Nonempty) (hpt : p ≠ t) (hmax : ∀ i ≠ t, y i ≤ y p) :
    logitMargin y t ht = dotProduct (classDiffVec t p) y := by
  rw [logitMargin, dotProduct_classDiffVec]
  congr 1
  apply le_antisymm
  · exact Finset.sup'_le ht y fun i hi ↦ hmax i (Finset.mem_erase.mp hi).1
  · exact Finset.le_sup' y (Finset.mem_erase.mpr ⟨hpt, Finset.mem_univ p⟩)

@[simp]
theorem logitMargin_pos_iff {c : ℕ} (y : Fin c → ℝ) (t : Fin c)
    (ht : (Finset.univ.erase t).Nonempty) :
    0 < logitMargin y t ht ↔ ∀ i ≠ t, y i < y t := by
  simp only [logitMargin, sub_pos, Finset.sup'_lt_iff]
  constructor
  · intro h i hit
    exact h i (Finset.mem_erase.mpr ⟨hit, Finset.mem_univ i⟩)
  · intro h i hi
    exact h i (Finset.mem_erase.mp hi).1

@[simp]
theorem logitMargin_neg_iff {c : ℕ} (y : Fin c → ℝ) (t : Fin c)
    (ht : (Finset.univ.erase t).Nonempty) :
    logitMargin y t ht < 0 ↔ ∃ i ≠ t, y t < y i := by
  simp only [logitMargin, sub_neg, Finset.lt_sup'_iff, Finset.mem_erase, Finset.mem_univ,
    and_true]

@[simp]
theorem logitMargin_nonpos_iff {c : ℕ} (y : Fin c → ℝ) (t : Fin c)
    (ht : (Finset.univ.erase t).Nonempty) :
    logitMargin y t ht ≤ 0 ↔ ∃ i ≠ t, y t ≤ y i := by
  obtain ⟨p, hp, hmax, hmargin⟩ := exists_runnerUp_logitMargin y t ht
  rw [hmargin, dotProduct_classDiffVec, sub_nonpos]
  exact ⟨fun h ↦ ⟨p, (Finset.mem_erase.mp hp).1, h⟩, fun ⟨i, hit, hi⟩ ↦ le_trans hi (hmax i hit)⟩

/-- Local invertibility of a map `f : α → β` on an open domain `U` onto `V` with explicit inverse
branch `invFun : β → α`. -/
def IsLocalInverseOn {α β : Type*} [TopologicalSpace α] (f : α → β) (U : Set α) (V : Set β)
    (invFun : β → α) : Prop :=
  IsOpen U ∧ Set.BijOn f U V ∧ Set.LeftInvOn invFun f U ∧ Set.RightInvOn invFun f V

theorem isLocalInverseOn_def {α β : Type*} [TopologicalSpace α] (f : α → β) (U : Set α)
    (V : Set β) (invFun : β → α) :
    IsLocalInverseOn f U V invFun ↔
      IsOpen U ∧ Set.BijOn f U V ∧ Set.LeftInvOn invFun f U ∧ Set.RightInvOn invFun f V := by rfl

@[simp]
theorem isLocalInverseOn_iff {α β : Type*} [TopologicalSpace α] {f : α → β} {U : Set α}
    {V : Set β} {invFun : β → α} :
    IsLocalInverseOn f U V invFun ↔
      IsOpen U ∧ Set.BijOn f U V ∧ Set.LeftInvOn invFun f U ∧ Set.RightInvOn invFun f V := by rfl

/-- Layer-`N` pre-image difference `Δh_{N:M}^{-1}(Ỹ, Y; θ) := h_{N:M}^{-1}(Ỹ) - h_{N:M}^{-1}(Y)`
associated with an inverse branch `invFun`. -/
noncomputable def preimageDiff {m n k l : Type*} (invFun : Matrix m n ℝ → Matrix k l ℝ)
    (Y_tilde Y : Matrix m n ℝ) : Matrix k l ℝ :=
  invFun Y_tilde - invFun Y

theorem preimageDiff_def {m n k l : Type*} (invFun : Matrix m n ℝ → Matrix k l ℝ)
    (Y_tilde Y : Matrix m n ℝ) :
    preimageDiff invFun Y_tilde Y = invFun Y_tilde - invFun Y := by rfl

@[simp, grind =]
theorem preimageDiff_apply {m n k l : Type*} (invFun : Matrix m n ℝ → Matrix k l ℝ)
    (Y_tilde Y : Matrix m n ℝ) (i : k) (j : l) :
    preimageDiff invFun Y_tilde Y i j = invFun Y_tilde i j - invFun Y i j := by rfl

@[simp, grind =]
theorem preimageDiff_self {m n k l : Type*} (invFun : Matrix m n ℝ → Matrix k l ℝ)
    (Y : Matrix m n ℝ) :
    preimageDiff invFun Y Y = 0 := by
  rw [preimageDiff]
  exact sub_self (invFun Y)

/-- Selective class-reassignment target predicate: every altered sample column `j ∈ S` is
reassigned away from class `t` (strictly negative class-`t` margin), while all remaining columns
`j ∉ S` are preserved (`Ỹ_{:, j} = Y_{:, j}`). -/
def IsSelectiveClassTarget {c s : ℕ} (Y Y_tilde : Matrix (Fin c) (Fin s) ℝ)
    (S : Finset (Fin s)) (t : Fin c) (ht : (Finset.univ.erase t).Nonempty) : Prop :=
  (∀ j ∈ S, logitMargin (fun i ↦ Y_tilde i j) t ht < 0) ∧
    (∀ j ∉ S, ∀ i : Fin c, Y_tilde i j = Y i j)

theorem isSelectiveClassTarget_def {c s : ℕ} (Y Y_tilde : Matrix (Fin c) (Fin s) ℝ)
    (S : Finset (Fin s)) (t : Fin c) (ht : (Finset.univ.erase t).Nonempty) :
    IsSelectiveClassTarget Y Y_tilde S t ht ↔
      (∀ j ∈ S, logitMargin (fun i ↦ Y_tilde i j) t ht < 0) ∧
        (∀ j ∉ S, ∀ i : Fin c, Y_tilde i j = Y i j) := by rfl

@[simp]
theorem isSelectiveClassTarget_iff {c s : ℕ} {Y Y_tilde : Matrix (Fin c) (Fin s) ℝ}
    {S : Finset (Fin s)} {t : Fin c} {ht : (Finset.univ.erase t).Nonempty} :
    IsSelectiveClassTarget Y Y_tilde S t ht ↔
      (∀ j ∈ S, logitMargin (fun i ↦ Y_tilde i j) t ht < 0) ∧
        (∀ j ∉ S, ∀ i : Fin c, Y_tilde i j = Y i j) := by rfl

end Papers.arxiv_2601_16880
