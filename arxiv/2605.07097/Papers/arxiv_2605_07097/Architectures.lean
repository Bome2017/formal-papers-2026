module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Gregory Cousins, Haitz
   Sáez de Ocáriz Borde, Bum Jun Kim, Simone Brugiapaglia, "Every Feedforward Neural Network
   Definable in an o-Minimal Structure Has Finite Sample Complexity", arXiv:2605.07097 (v1),
   https://arxiv.org/abs/2605.07097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07097.ClassificationGuarantees
public import Papers.arxiv_2605_07097.ModernActivations
public import Papers.arxiv_2605_07097.RegressionGuarantees
public import Papers.arxiv_2605_07097.StructuredLayers

/-!
# Definability and Sample Complexity of Fixed MLP and Transformer Architectures

Formalizes Section 4.2 (`\label{s:Examples__ss:Architectures}`) and the Appendix B.3 proofs of
Corollaries 4.14 and 4.15 of Kratsios, Cousins, Sáez de Ocáriz Borde, Kim, and Brugiapaglia
(`arXiv:2605.07097v1`):

1. **Modern scalar activation predicate**: `IsModernScalarActivation` unifying all scalar
   activations from Proposition 4.5 / Proposition B.6 (`sigmoidActivation`, `tanhActivation`,
   `softplusActivation`, `reluActivation`, `leakyReluActivation`, `eluActivation`,
   `seluActivation`, `reluPowActivation`, `hardThresholdActivation`, `hardTanhActivation`,
   `hardSigmoidActivation`, `geluTanhActivation`, `swishActivation`, `softsignActivation`,
   `mishActivation`) and proving `ℝ_{an,exp}`-definability
   (`IsModernScalarActivation.isDefinableFun_anExp`).
2. **Multi-layer perceptrons (Corollary 4.14)**: `mlpParamDim`, `mlpLayerParam`, `packMLPParams`,
   `mlpHiddenState`, `mlpEval`, general o-minimal definability `mlp_definable`, `ℝ_{an,exp}`
   definability `mlp_definable_anExp`, and binary classification and regression sample complexity
   guarantees `mlp_sample_complexity_classification` and `mlp_sample_complexity_regression`.
3. **Transformers (Corollary 4.15)**: `transformerBlockParamDim`, `transformerParamDim`,
   `TransformerArchitecture`, `tokenSeqDom`, `transformerEmb`, `transformerBlockParam`,
   `transformerReadoutParam`, `packTransformerBlockParams`, `packTransformerParams`,
   `transformerPostAttn`, `transformerBlockEval`, `transformerState`, `transformerEval`,
   `transformer_definable`, `transformer_definable_anExp`,
   `transformer_definable_anExp_tokenSeqDom`, `transformer_sample_complexity_classification`, and
   `transformer_sample_complexity_regression`.
4. **Joint non-degenerate domain witnesses**: `clippedSquaredLoss`, `mlp_nontrivial_witness`,
   `mlp_input_separation_witness`, and `transformer_nontrivial_witness`.

## Main declarations

- `IsModernScalarActivation`, `IsModernScalarActivation.isDefinableFun_anExp`
- `mlpParamDim`, `mlpLayerParam`, `packMLPParams`, `mlpHiddenState`, `mlpEval`, `mlp_definable`,
  `mlp_definable_anExp`, `mlp_sample_complexity_classification`, `mlp_sample_complexity_regression`
- `transformerBlockParamDim`, `transformerParamDim`, `TransformerArchitecture`, `tokenSeqDom`,
  `transformerEmb`, `transformerBlockParam`, `transformerReadoutParam`,
  `packTransformerBlockParams`, `packTransformerParams`, `transformerPostAttn`,
  `transformerBlockEval`, `transformerState`, `transformerEval`, `transformer_definable`,
  `transformer_definable_anExp`, `transformer_definable_anExp_tokenSeqDom`,
  `transformer_sample_complexity_classification`, `transformer_sample_complexity_regression`
- `clippedSquaredLoss`, `clippedSquaredLoss_definable`, `mlp_nontrivial_witness`,
  `mlp_input_separation_witness`, `transformer_nontrivial_witness`

## Source correspondence

- `00___arxiv.tex` (`arXiv:2605.07097v1`):
  - `\label{prop:modern_activations_definable__compressed}` (`L661-667`):
    `IsModernScalarActivation`, `IsModernScalarActivation.isDefinableFun_anExp`.
  - `\label{cor:fixed_mlp_sample_complexity}` (`L920-948`, proof `L2985-2988`): `mlpParamDim`,
    `mlpLayerParam`, `packMLPParams`, `mlpHiddenState`, `mlpEval`, `mlp_definable`,
    `mlp_definable_anExp`, `mlp_sample_complexity_classification`,
    `mlp_sample_complexity_regression`.
  - `\label{cor:fixed_transformer_sample_complexity}` (`L951-1069`, proof `L2990-2992`):
    `transformerBlockParamDim`, `transformerParamDim`, `TransformerArchitecture`, `tokenSeqDom`,
    `transformerPostAttn`, `transformerBlockEval`, `transformerState`, `transformerEval`,
    `transformer_definable`, `transformer_definable_anExp`,
    `transformer_sample_complexity_classification`, `transformer_sample_complexity_regression`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_07097

open MeasureTheory Set Finset Function
open Real (OMinimalStructure)
open scoped Matrix BigOperators

/-! ### 1. Modern Scalar Activation Predicate -/

/-- Predicate asserting that `σ : ℝ → ℝ` is one of the modern scalar activation functions covered
by Proposition 4.5 / Proposition B.6. -/
def IsModernScalarActivation (σ : ℝ → ℝ) : Prop :=
  σ = sigmoidActivation ∨
    σ = tanhActivation ∨
    σ = softplusActivation ∨
    σ = reluActivation ∨
    (∃ α : ℝ, σ = leakyReluActivation α) ∨
    (∃ α : ℝ, σ = eluActivation α) ∨
    (∃ lam α : ℝ, σ = seluActivation lam α) ∨
    (∃ p : ℕ, σ = reluPowActivation p) ∨
    (∃ θ₀ : ℝ, σ = hardThresholdActivation θ₀) ∨
    σ = hardTanhActivation ∨
    σ = hardSigmoidActivation ∨
    σ = geluTanhActivation ∨
    (∃ β : ℝ, σ = fun x ↦ swishActivation x β) ∨
    σ = softsignActivation ∨
    σ = mishActivation

/-- Definitional expansion of `IsModernScalarActivation`. -/
lemma isModernScalarActivation_def (σ : ℝ → ℝ) :
    IsModernScalarActivation σ =
      (σ = sigmoidActivation ∨
        σ = tanhActivation ∨
        σ = softplusActivation ∨
        σ = reluActivation ∨
        (∃ α : ℝ, σ = leakyReluActivation α) ∨
        (∃ α : ℝ, σ = eluActivation α) ∨
        (∃ lam α : ℝ, σ = seluActivation lam α) ∨
        (∃ p : ℕ, σ = reluPowActivation p) ∨
        (∃ θ₀ : ℝ, σ = hardThresholdActivation θ₀) ∨
        σ = hardTanhActivation ∨
        σ = hardSigmoidActivation ∨
        σ = geluTanhActivation ∨
        (∃ β : ℝ, σ = fun x ↦ swishActivation x β) ∨
        σ = softsignActivation ∨
        σ = mishActivation) := by rfl

/-- `sigmoidActivation` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_sigmoid : IsModernScalarActivation sigmoidActivation :=
  Or.inl rfl

/-- `tanhActivation` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_tanh : IsModernScalarActivation tanhActivation :=
  Or.inr (Or.inl rfl)

/-- `softplusActivation` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_softplus : IsModernScalarActivation softplusActivation :=
  Or.inr (Or.inr (Or.inl rfl))

/-- `reluActivation` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_relu : IsModernScalarActivation reluActivation :=
  Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- `leakyReluActivation α` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_leakyRelu (α : ℝ) :
    IsModernScalarActivation (leakyReluActivation α) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, rfl⟩))))

/-- `eluActivation α` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_elu (α : ℝ) :
    IsModernScalarActivation (eluActivation α) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, rfl⟩)))))

/-- `seluActivation lam α` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_selu (lam α : ℝ) :
    IsModernScalarActivation (seluActivation lam α) := by
  rw [isModernScalarActivation_def]
  right; right; right; right; right; right
  exact Or.inl ⟨lam, α, rfl⟩

/-- `reluPowActivation p` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_reluPow (p : ℕ) :
    IsModernScalarActivation (reluPowActivation p) := by
  rw [isModernScalarActivation_def]
  right; right; right; right; right; right; right
  exact Or.inl ⟨p, rfl⟩

/-- `hardThresholdActivation θ₀` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_hardThreshold (θ₀ : ℝ) :
    IsModernScalarActivation (hardThresholdActivation θ₀) := by
  rw [isModernScalarActivation_def]
  right; right; right; right; right; right; right; right
  exact Or.inl ⟨θ₀, rfl⟩

/-- `hardTanhActivation` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_hardTanh : IsModernScalarActivation hardTanhActivation := by
  rw [isModernScalarActivation_def]; tauto

/-- `hardSigmoidActivation` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_hardSigmoid : IsModernScalarActivation hardSigmoidActivation := by
  rw [isModernScalarActivation_def]; tauto

/-- `geluTanhActivation` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_geluTanh : IsModernScalarActivation geluTanhActivation := by
  rw [isModernScalarActivation_def]; tauto

/-- `fun x ↦ swishActivation x β` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_swish (β : ℝ) :
    IsModernScalarActivation (fun x ↦ swishActivation x β) := by
  rw [isModernScalarActivation_def]
  right; right; right; right; right; right; right; right; right; right; right; right
  exact Or.inl ⟨β, rfl⟩

/-- `softsignActivation` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_softsign : IsModernScalarActivation softsignActivation := by
  rw [isModernScalarActivation_def]; tauto

/-- `mishActivation` satisfies `IsModernScalarActivation`. -/
theorem isModernScalarActivation_mish : IsModernScalarActivation mishActivation := by
  rw [isModernScalarActivation_def]; tauto

/-- Every modern scalar activation is globally definable in `Real.anExpOMinimalStructure`. -/
theorem IsModernScalarActivation.isDefinableFun_anExp {σ : ℝ → ℝ}
    (hσ : IsModernScalarActivation σ) :
    Real.anExpOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ σ (x 0)) := by
  rcases hσ with rfl | rfl | rfl | rfl | ⟨α, rfl⟩ | ⟨α, rfl⟩ | ⟨lam, α, rfl⟩ | ⟨p, rfl⟩ |
      ⟨θ₀, rfl⟩ | rfl | rfl | rfl | ⟨β, rfl⟩ | rfl | rfl
  · exact sigmoid_definable.2.2.2
  · exact tanh_definable.2.2.2
  · exact softplus_definable.2.2.2
  · exact relu_definable.2.2 Real.anExpOMinimalStructure
  · exact (leakyRelu_definable α).2.2 Real.anExpOMinimalStructure
  · exact (elu_definable α).2
  · exact (selu_definable lam α).2
  · exact (reluPow_definable p).2.2 Real.anExpOMinimalStructure
  · exact (hardThreshold_definable θ₀).2.2 Real.anExpOMinimalStructure
  · exact hardTanh_definable.2.2 Real.anExpOMinimalStructure
  · exact hardSigmoid_definable.2.2 Real.anExpOMinimalStructure
  · exact geluTanh_definable.2.2.2
  · exact (swish_definable.2.2.2.2 β).2
  · exact softsign_definable.2.2.2.2.2 Real.anExpOMinimalStructure
  · exact mish_definable.2

/-! ### 2. Multi-Layer Perceptrons (Corollary 4.14) -/

/-- Total parameter dimension `P = ∑_{l=0}^L d_{l+1} (d_l + 1)` of an MLP with depth `L` and
layer widths `d : Fin (L + 2) → ℕ`. -/
@[expose] def mlpParamDim (L : ℕ) (d : Fin (L + 2) → ℕ) : ℕ :=
  ∑ l : Fin (L + 1), d l.succ * (d l.castSucc + 1)

/-- Definitional expansion of `mlpParamDim`. -/
lemma mlpParamDim_def (L : ℕ) (d : Fin (L + 2) → ℕ) :
    mlpParamDim L d = ∑ l : Fin (L + 1), d l.succ * (d l.castSucc + 1) := by rfl

/-- Extract the flattened affine layer parameter vector `(vec(A_l), b_l)` for layer
`l : Fin (L + 1)` from `θ : Fin (mlpParamDim L d) → ℝ`. -/
def mlpLayerParam (L : ℕ) (d : Fin (L + 2) → ℕ) (θ : Fin (mlpParamDim L d) → ℝ)
    (l : Fin (L + 1)) : Fin (d l.succ * d l.castSucc + d l.succ) → ℝ :=
  fun i ↦ θ (fintypeBlockEquiv (Fin (L + 1)) (fun m ↦ d m.succ * (d m.castSucc + 1))
    ⟨l, Fin.cast (Nat.mul_add_one (d l.succ) (d l.castSucc)).symm i⟩)

/-- Definitional expansion of `mlpLayerParam`. -/
lemma mlpLayerParam_def (L : ℕ) (d : Fin (L + 2) → ℕ) (θ : Fin (mlpParamDim L d) → ℝ)
    (l : Fin (L + 1)) (i : Fin (d l.succ * d l.castSucc + d l.succ)) :
    mlpLayerParam L d θ l i =
      θ (fintypeBlockEquiv (Fin (L + 1)) (fun m ↦ d m.succ * (d m.castSucc + 1))
        ⟨l, Fin.cast (Nat.mul_add_one (d l.succ) (d l.castSucc)).symm i⟩) := by rfl

/-- Pack layerwise weight matrices `A` and bias vectors `b` into a parameter vector in
`Fin (mlpParamDim L d) → ℝ`. -/
def packMLPParams (L : ℕ) (d : Fin (L + 2) → ℕ)
    (A : ∀ l : Fin (L + 1), Matrix (Fin (d l.succ)) (Fin (d l.castSucc)) ℝ)
    (b : ∀ l : Fin (L + 1), Fin (d l.succ) → ℝ) : Fin (mlpParamDim L d) → ℝ :=
  fintypeBlockConcat (Fin (L + 1)) fun l ↦
    Fin.append (vecMatrix (A l)) (b l) ∘ Fin.cast (Nat.mul_add_one (d l.succ) (d l.castSucc))

/-- Definitional expansion of `packMLPParams`. -/
lemma packMLPParams_def (L : ℕ) (d : Fin (L + 2) → ℕ)
    (A : ∀ l : Fin (L + 1), Matrix (Fin (d l.succ)) (Fin (d l.castSucc)) ℝ)
    (b : ∀ l : Fin (L + 1), Fin (d l.succ) → ℝ) :
    packMLPParams L d A b =
      fintypeBlockConcat (Fin (L + 1)) fun l ↦
        Fin.append (vecMatrix (A l)) (b l) ∘
          Fin.cast (Nat.mul_add_one (d l.succ) (d l.castSucc)) := by rfl

/-- Unpacking layer `l` from `packMLPParams L d A b` recovers `Fin.append (vecMatrix (A l)) (b l)`.
-/
@[simp] theorem mlpLayerParam_packMLPParams (L : ℕ) (d : Fin (L + 2) → ℕ)
    (A : ∀ l : Fin (L + 1), Matrix (Fin (d l.succ)) (Fin (d l.castSucc)) ℝ)
    (b : ∀ l : Fin (L + 1), Fin (d l.succ) → ℝ) (l : Fin (L + 1)) :
    mlpLayerParam L d (packMLPParams L d A b) l = Fin.append (vecMatrix (A l)) (b l) := by
  ext i
  rw [mlpLayerParam_def, packMLPParams_def, fintypeBlockConcat_apply_equiv]
  exact congrArg (Fin.append (vecMatrix (A l)) (b l)) (Fin.ext rfl)

/-- Hidden activation state `x^{(k)} ∈ ℝ^{d_k}` (`0 ≤ k ≤ L`) of an `L`-hidden-layer MLP. -/
def mlpHiddenState (L : ℕ) (d : Fin (L + 2) → ℕ) (σ : Fin L → ℝ → ℝ)
    (x : Fin (d 0) → ℝ) (θ : Fin (mlpParamDim L d) → ℝ) :
    ∀ k : Fin (L + 1), Fin (d k.castSucc) → ℝ :=
  Fin.induction x fun k prev ↦
    coordwiseActivation (σ k) (d k.succ.castSucc)
      (affineLayerParamEval prev (mlpLayerParam L d θ k.castSucc))

/-- Definitional expansion of `mlpHiddenState`. -/
lemma mlpHiddenState_def (L : ℕ) (d : Fin (L + 2) → ℕ) (σ : Fin L → ℝ → ℝ)
    (x : Fin (d 0) → ℝ) (θ : Fin (mlpParamDim L d) → ℝ) (k : Fin (L + 1)) :
    mlpHiddenState L d σ x θ k =
      Fin.induction (motive := fun m : Fin (L + 1) ↦ Fin (d m.castSucc) → ℝ) x
        (fun m prev ↦ coordwiseActivation (σ m) (d m.succ.castSucc)
          (affineLayerParamEval prev (mlpLayerParam L d θ m.castSucc))) k := by rfl

/-- Base step `x^{(0)} = x` of the MLP hidden-state recurrence. -/
@[simp] theorem mlpHiddenState_zero (L : ℕ) (d : Fin (L + 2) → ℕ) (σ : Fin L → ℝ → ℝ)
    (x : Fin (d 0) → ℝ) (θ : Fin (mlpParamDim L d) → ℝ) :
    mlpHiddenState L d σ x θ 0 = x := by
  rw [mlpHiddenState_def]
  exact Fin.induction_zero (motive := fun m : Fin (L + 1) ↦ Fin (d m.castSucc) → ℝ) x _

/-- Inductive step `x^{(k+1)} = σ_k•(A_k x^{(k)} + b_k)` of the MLP hidden-state recurrence. -/
@[simp] theorem mlpHiddenState_succ (L : ℕ) (d : Fin (L + 2) → ℕ) (σ : Fin L → ℝ → ℝ)
    (x : Fin (d 0) → ℝ) (θ : Fin (mlpParamDim L d) → ℝ) (k : Fin L) :
    mlpHiddenState L d σ x θ k.succ =
      coordwiseActivation (σ k) (d k.succ.castSucc)
        (affineLayerParamEval (mlpHiddenState L d σ x θ k.castSucc)
          (mlpLayerParam L d θ k.castSucc)) := by
  rw [mlpHiddenState_def]
  exact Fin.induction_succ (motive := fun m : Fin (L + 1) ↦ Fin (d m.castSucc) → ℝ) x _ k

/-- Forward pass `f_θ(x) = A_L x^{(L)} + b_L` of an `L`-hidden-layer MLP. -/
def mlpEval (L : ℕ) (d : Fin (L + 2) → ℕ) (σ : Fin L → ℝ → ℝ)
    (x : Fin (d 0) → ℝ) (θ : Fin (mlpParamDim L d) → ℝ) : Fin (d (Fin.last (L + 1))) → ℝ :=
  affineLayerParamEval (mlpHiddenState L d σ x θ (Fin.last L))
    (mlpLayerParam L d θ (Fin.last L))

/-- Definitional expansion of `mlpEval`. -/
lemma mlpEval_def (L : ℕ) (d : Fin (L + 2) → ℕ) (σ : Fin L → ℝ → ℝ)
    (x : Fin (d 0) → ℝ) (θ : Fin (mlpParamDim L d) → ℝ) :
    mlpEval L d σ x θ =
      affineLayerParamEval (mlpHiddenState L d σ x θ (Fin.last L))
        (mlpLayerParam L d θ (Fin.last L)) := by rfl

/-- Evaluating `mlpEval` on packed weights `(A, b)` reduces the final readout to
`A_L *ᵥ x^{(L)} + b_L`. -/
@[simp] theorem mlpEval_packMLPParams (L : ℕ) (d : Fin (L + 2) → ℕ) (σ : Fin L → ℝ → ℝ)
    (x : Fin (d 0) → ℝ)
    (A : ∀ l : Fin (L + 1), Matrix (Fin (d l.succ)) (Fin (d l.castSucc)) ℝ)
    (b : ∀ l : Fin (L + 1), Fin (d l.succ) → ℝ) :
    mlpEval L d σ x (packMLPParams L d A b) =
      A (Fin.last L) *ᵥ mlpHiddenState L d σ x (packMLPParams L d A b) (Fin.last L) +
        b (Fin.last L) := by
  rw [mlpEval_def, mlpLayerParam_packMLPParams, affineLayerParamEval_append]

private lemma isDefinableMap_mlpLayerParam (S : OMinimalStructure) (L : ℕ) (d : Fin (L + 2) → ℕ)
    (l : Fin (L + 1)) :
    S.IsDefinableMap Set.univ (fun z : Fin (d 0 + mlpParamDim L d) → ℝ ↦
      mlpLayerParam L d (OMinimalStructure.splitRight z) l) := by
  have hU := OMinimalStructure.IsDefinable.univ S (d 0 + mlpParamDim L d)
  refine ⟨hU, fun i ↦ ?_⟩
  exact OMinimalStructure.IsDefinableFun.proj hU (Fin.natAdd (d 0)
    (fintypeBlockEquiv (Fin (L + 1)) (fun m ↦ d m.succ * (d m.castSucc + 1))
      ⟨l, Fin.cast (Nat.mul_add_one (d l.succ) (d l.castSucc)).symm i⟩))

private lemma isDefinableMap_mlpAffineStep (S : OMinimalStructure) (L : ℕ) (d : Fin (L + 2) → ℕ)
    (l : Fin (L + 1))
    {prev : (Fin (d 0 + mlpParamDim L d) → ℝ) → Fin (d l.castSucc) → ℝ}
    (hprev : S.IsDefinableMap Set.univ prev) :
    S.IsDefinableMap Set.univ (fun z : Fin (d 0 + mlpParamDim L d) → ℝ ↦
      affineLayerParamEval (prev z) (mlpLayerParam L d (OMinimalStructure.splitRight z) l)) := by
  have hPair := isDefinableMap_finAppend hprev (isDefinableMap_mlpLayerParam S L d l)
  exact isDefinableMap_congr
    (((affine_layer_definable (d l.castSucc) (d l.succ)).2.2.2 S).comp hPair
      (Set.mapsTo_univ _ _))
    fun z _ ↦ by
      change affineLayerMap (Fin.append (prev z) _) = _
      rw [affineLayerMap_def, OMinimalStructure.splitLeft_append,
        OMinimalStructure.splitRight_append]

/-- Joint definability of `mlpEval` in inputs and parameters over any o-minimal structure `S`
where all hidden activations `σ l` are `S`-definable on `ℝ`. -/
theorem mlp_definable {S : OMinimalStructure} (L : ℕ) (d : Fin (L + 2) → ℕ)
    (σ : Fin L → ℝ → ℝ)
    (hσ : ∀ l : Fin L, S.IsDefinableFun Set.univ (fun t : Fin 1 → ℝ ↦ σ l (t 0))) :
    S.IsDefinableMap Set.univ (fun z : Fin (d 0 + mlpParamDim L d) → ℝ ↦
      mlpEval L d σ (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)) := by
  have hU := OMinimalStructure.IsDefinable.univ S (d 0 + mlpParamDim L d)
  have hHid : ∀ k : Fin (L + 1),
      S.IsDefinableMap Set.univ (fun z : Fin (d 0 + mlpParamDim L d) → ℝ ↦
        mlpHiddenState L d σ (OMinimalStructure.splitLeft z)
          (OMinimalStructure.splitRight z) k) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      exact isDefinableMap_congr (isDefinableMap_splitLeft S hU) fun z _ ↦
        (mlpHiddenState_zero L d σ _ _).symm
    | succ k ih =>
      have haff := isDefinableMap_mlpAffineStep S L d k.castSucc ih
      have hact := isDefinableMap_coordwiseActivation_univ (S := S) (σ := σ k) (d k.succ.castSucc)
        (hσ k)
      exact isDefinableMap_congr (hact.comp haff (Set.mapsTo_univ _ _)) fun z _ ↦
        (mlpHiddenState_succ L d σ _ _ k).symm
  exact isDefinableMap_congr
    (isDefinableMap_mlpAffineStep S L d (Fin.last L) (hHid (Fin.last L)))
    fun _ _ ↦ rfl

/-- **Corollary 4.14 (Definability of Fixed MLPs).** Any fixed finite MLP using modern scalar
activations is jointly definable in `Real.anExpOMinimalStructure` on `ℝ^{d_0} × ℝ^P`. -/
theorem mlp_definable_anExp (L : ℕ) (d : Fin (L + 2) → ℕ) (σ : Fin L → ℝ → ℝ)
    (hσ : ∀ l : Fin L, IsModernScalarActivation (σ l)) :
    Real.anExpOMinimalStructure.IsDefinableMap Set.univ
      (fun z : Fin (d 0 + mlpParamDim L d) → ℝ ↦
        mlpEval L d σ (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)) :=
  mlp_definable L d σ fun l ↦ (hσ l).isDefinableFun_anExp

/-- **Corollary 4.14 (MLP Binary Classification Sample Complexity).** Every fixed finite MLP with
modern scalar activations has finite VC binary-classification sample complexity at any scalar output
coordinate `idx`. -/
theorem mlp_sample_complexity_classification (L : ℕ) (d : Fin (L + 2) → ℕ)
    (σ : Fin L → ℝ → ℝ) (hσ : ∀ l : Fin L, IsModernScalarActivation (σ l))
    (idx : Fin (d (Fin.last (L + 1)))) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (P : Measure ((Fin (d 0) → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)))
        [IsProbabilityMeasure P]
        {N : ℕ} (_ : 0 < N)
        {Z : Fin N → Ω → (Fin (d 0) → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)}
        (_ : ∀ i, Measurable (Z i))
        (_ : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ)
        (_ : ProbabilityTheory.iIndepFun Z μ)
        {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 →
        classificationSampleConst * (K + Real.log (1 / δ)) / ε ^ 2 ≤ (N : ℝ) →
        1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ : Fin (mlpParamDim L d) → ℝ, r =
          |∫ p, zeroOneAgree (posIndicator (mlpEval L d σ p.1 θ idx)) p.2.1 ∂P -
            (1 / (N : ℝ)) * ∑ i : Fin N,
              zeroOneAgree (posIndicator (mlpEval L d σ (Z i ω).1 θ idx)) (Z i ω).2.1|} ≤ ε} :=
  definable_scalar_classification_sample_complexity
    (fun x θ ↦ mlpEval L d σ x θ idx) ((mlp_definable_anExp L d σ hσ).2 idx)

/-- **Corollary 4.14 (MLP Regression Sample Complexity).** Every fixed finite MLP with modern
scalar activations has finite regression sample complexity against any `ℝ_{an,exp}`-definable
`[0, 1]`-valued loss `ℓ`. -/
theorem mlp_sample_complexity_regression (L : ℕ) (d : Fin (L + 2) → ℕ) (σ : Fin L → ℝ → ℝ)
    (hσ : ∀ l : Fin L, IsModernScalarActivation (σ l))
    {ℓ : (Fin (d (Fin.last (L + 1))) → ℝ) → (Fin (d (Fin.last (L + 1))) → ℝ) → ℝ}
    (hℓ : Real.anExpOMinimalStructure.IsDefinableFun Set.univ
      (fun z : Fin (d (Fin.last (L + 1)) + d (Fin.last (L + 1))) → ℝ ↦
        ℓ (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)))
    (hℓ01 : ∀ y₁ y₂, ℓ y₁ y₂ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ]
      (P : Measure ((Fin (d 0) → ℝ) × (Fin (d (Fin.last (L + 1))) → ℝ)))
      [IsProbabilityMeasure P] {N : ℕ}, 0 < N →
      ∀ {Z : Fin N → Ω → (Fin (d 0) → ℝ) × (Fin (d (Fin.last (L + 1))) → ℝ)},
        (∀ i, Measurable (Z i)) → (∀ i, ProbabilityTheory.HasLaw (Z i) P μ) →
        ProbabilityTheory.iIndepFun Z μ →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 →
        regressionSampleConst * (K * (Real.log (K / ε)) ^ 2 + Real.log (1 / δ)) / ε ^ 2 ≤
          (N : ℝ) →
        1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ : Fin (mlpParamDim L d) → ℝ,
          r = |∫ q, ℓ (mlpEval L d σ q.1 θ) q.2 ∂P -
            (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (mlpEval L d σ (Z i ω).1 θ) (Z i ω).2|} ≤ ε} :=
  definable_map_regression_sample_complexity Real.anExpOMinimalStructure
    (mlp_definable_anExp L d σ hσ) hℓ hℓ01

/-! ### 3. Fixed Finite Transformers (Corollary 4.15) -/

/-- Parameter count of one transformer block with input width `d_prev`, output width `d_curr`,
`H` attention heads, key/value dimensions `(d_k, d_v)`, and feed-forward hidden width `d_ff`:
`H d_prev (2 d_k + d_v) + H d_v d_curr + d_prev d_curr + d_ff (2 d_curr + 1) + d_curr`. -/
@[expose] def transformerBlockParamDim (d_prev d_curr H d_k d_v d_ff : ℕ) : ℕ :=
  H * d_prev * (2 * d_k + d_v) + H * d_v * d_curr + d_prev * d_curr +
    d_ff * (2 * d_curr + 1) + d_curr

/-- Definitional expansion of `transformerBlockParamDim`. -/
lemma transformerBlockParamDim_def (d_prev d_curr H d_k d_v d_ff : ℕ) :
    transformerBlockParamDim d_prev d_curr H d_k d_v d_ff =
      H * d_prev * (2 * d_k + d_v) + H * d_v * d_curr + d_prev * d_curr +
        d_ff * (2 * d_curr + 1) + d_curr := by rfl

/-- Total parameter dimension `P` of an `L`-block transformer over vocabulary size `N`, widths `d`,
per-layer heads/key/value/FFN sizes `(H, d_k, d_v, d_ff)`, and output width `d_out`. -/
@[expose] def transformerParamDim (N L d_out : ℕ) (d : Fin (L + 1) → ℕ)
    (H d_k d_v d_ff : Fin L → ℕ) : ℕ :=
  N * d 0 +
    (∑ l : Fin L, transformerBlockParamDim (d l.castSucc) (d l.succ) (H l) (d_k l) (d_v l)
      (d_ff l)) +
    d_out * (d (Fin.last L) + 1)

/-- Definitional expansion of `transformerParamDim`. -/
lemma transformerParamDim_def (N L d_out : ℕ) (d : Fin (L + 1) → ℕ)
    (H d_k d_v d_ff : Fin L → ℕ) :
    transformerParamDim N L d_out d H d_k d_v d_ff =
      N * d 0 +
        (∑ l : Fin L, transformerBlockParamDim (d l.castSucc) (d l.succ) (H l) (d_k l) (d_v l)
          (d_ff l)) +
        d_out * (d (Fin.last L) + 1) := by rfl

/-- Decomposition of `transformerBlockParamDim` into MHA, residual projection, FFN-1, and FFN-2
blocks. -/
lemma transformerBlockParamDim_split (d_prev d_curr H d_k d_v d_ff : ℕ) :
    (H * (2 * d_k * d_prev + d_v * d_prev) + d_curr * (H * d_v) + d_curr * d_prev) +
      ((d_ff * d_curr + d_ff) + (d_curr * d_ff + d_curr)) =
    transformerBlockParamDim d_prev d_curr H d_k d_v d_ff := by
  rw [transformerBlockParamDim_def]; ring

/-- Decomposition of `transformerParamDim` into embedding, block stack, and affine readout blocks.
-/
lemma transformerParamDim_split (N L d_out : ℕ) (d : Fin (L + 1) → ℕ)
    (H d_k d_v d_ff : Fin L → ℕ) :
    (N * d 0 + ∑ l : Fin L, transformerBlockParamDim (d l.castSucc) (d l.succ) (H l) (d_k l)
      (d_v l) (d_ff l)) + (d_out * d (Fin.last L) + d_out) =
    transformerParamDim N L d_out d H d_k d_v d_ff := by
  rw [transformerParamDim_def, Nat.mul_add_one]

/-- Fixed architectural dimensions and non-trainable layer components (positional encodings,
normalization partitions/affine scales, attention temperature, and per-layer activations) of a
finite post-LN transformer architecture. -/
structure TransformerArchitecture where
  /-- Vocabulary size `N ∈ ℕ_+`. -/
  vocabSize : ℕ
  /-- Number of transformer blocks `L ∈ ℕ_+`. -/
  depth : ℕ
  /-- Fixed sequence length `T ∈ ℕ_+`. -/
  seqLen : ℕ
  /-- Per-token readout dimension `d_out ∈ ℕ_+`. -/
  outDim : ℕ
  /-- Strict positivity of `vocabSize`. -/
  vocabSize_pos : 0 < vocabSize
  /-- Strict positivity of `depth`. -/
  depth_pos : 0 < depth
  /-- Strict positivity of `seqLen`. -/
  seqLen_pos : 0 < seqLen
  /-- Strict positivity of `outDim`. -/
  outDim_pos : 0 < outDim
  /-- Residual-stream widths `d_0, d_1, ..., d_L ∈ ℕ_+`. -/
  width : Fin (depth + 1) → ℕ
  /-- Strict positivity of all residual-stream widths. -/
  width_pos : ∀ l : Fin (depth + 1), 0 < width l
  /-- Number of attention heads `H_l ∈ ℕ_+` per block. -/
  numHeads : Fin depth → ℕ
  /-- Strict positivity of `numHeads l`. -/
  numHeads_pos : ∀ l : Fin depth, 0 < numHeads l
  /-- Key/query dimension `d_{k,l} ∈ ℕ_+` per block. -/
  keyDim : Fin depth → ℕ
  /-- Strict positivity of `keyDim l`. -/
  keyDim_pos : ∀ l : Fin depth, 0 < keyDim l
  /-- Value dimension `d_{v,l} ∈ ℕ_+` per block. -/
  valDim : Fin depth → ℕ
  /-- Strict positivity of `valDim l`. -/
  valDim_pos : ∀ l : Fin depth, 0 < valDim l
  /-- Feed-forward hidden dimension `d_{ff,l} ∈ ℕ_+` per block. -/
  ffDim : Fin depth → ℕ
  /-- Strict positivity of `ffDim l`. -/
  ffDim_pos : ∀ l : Fin depth, 0 < ffDim l
  /-- Inverse-temperature scaling `λ > 0` inside attention softmax. -/
  attnScale : ℝ
  /-- Strict positivity of `attnScale`. -/
  attnScale_pos : 0 < attnScale
  /-- Variance stabilization constant `ε > 0` in normalization layers. -/
  normEps : ℝ
  /-- Strict positivity of `normEps`. -/
  normEps_pos : 0 < normEps
  /-- Fixed positional encoding table `PE : Fin seqLen → Fin (width 0) → ℝ`. -/
  posEnc : Fin seqLen → Fin (width 0) → ℝ
  /-- Post-attention coordinate partition `blocks₁ l` for block `l`. -/
  blocks₁ : ∀ l : Fin depth, Fin (width l.succ) → Finset (Fin (width l.succ))
  /-- Partition property for `blocks₁ l`. -/
  blocks₁_part : ∀ l : Fin depth, IsCoordPartition (blocks₁ l)
  /-- Fixed post-attention normalization scale `γ_{l, 1}`. -/
  gamma₁ : ∀ l : Fin depth, Fin (width l.succ) → ℝ
  /-- Fixed post-attention normalization shift `β_{l, 1}`. -/
  beta₁ : ∀ l : Fin depth, Fin (width l.succ) → ℝ
  /-- Post-FFN coordinate partition `blocks₂ l` for block `l`. -/
  blocks₂ : ∀ l : Fin depth, Fin (width l.succ) → Finset (Fin (width l.succ))
  /-- Partition property for `blocks₂ l`. -/
  blocks₂_part : ∀ l : Fin depth, IsCoordPartition (blocks₂ l)
  /-- Fixed post-FFN normalization scale `γ_{l, 2}`. -/
  gamma₂ : ∀ l : Fin depth, Fin (width l.succ) → ℝ
  /-- Fixed post-FFN normalization shift `β_{l, 2}`. -/
  beta₂ : ∀ l : Fin depth, Fin (width l.succ) → ℝ
  /-- Fixed scalar activation `σ_l : ℝ → ℝ` for block `l`. -/
  act : Fin depth → ℝ → ℝ

namespace TransformerArchitecture

/-- Total trainable parameter dimension of `arch : TransformerArchitecture`. -/
@[expose] def paramDim (arch : TransformerArchitecture) : ℕ :=
  transformerParamDim arch.vocabSize arch.depth arch.outDim arch.width arch.numHeads arch.keyDim
    arch.valDim arch.ffDim

/-- Definitional expansion of `TransformerArchitecture.paramDim`. -/
lemma paramDim_def (arch : TransformerArchitecture) :
    arch.paramDim = transformerParamDim arch.vocabSize arch.depth arch.outDim arch.width
      arch.numHeads arch.keyDim arch.valDim arch.ffDim := by rfl

/-- Splitting `arch.paramDim` into embedding, block-stack, and readout dimensions. -/
lemma paramDim_split (arch : TransformerArchitecture) :
    (arch.vocabSize * arch.width 0 + ∑ l : Fin arch.depth,
      transformerBlockParamDim (arch.width l.castSucc) (arch.width l.succ)
        (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l)) +
      (arch.outDim * arch.width (Fin.last arch.depth) + arch.outDim) = arch.paramDim :=
  transformerParamDim_split arch.vocabSize arch.depth arch.outDim arch.width arch.numHeads
    arch.keyDim arch.valDim arch.ffDim

end TransformerArchitecture

/-- Discrete token-sequence domain `{1, ..., N}^T ⊆ ℝ^T`. -/
def tokenSeqDom (N T : ℕ) : Set (Fin T → ℝ) :=
  {X | ∀ t : Fin T, ∃ i : Fin N, X t = (i.1 + 1 : ℝ)}

/-- Definitional expansion of `tokenSeqDom`. -/
lemma tokenSeqDom_def (N T : ℕ) :
    tokenSeqDom N T = {X : Fin T → ℝ | ∀ t : Fin T, ∃ i : Fin N, X t = (i.1 + 1 : ℝ)} := by rfl

/-- Membership characterization for `tokenSeqDom`. -/
@[simp] theorem mem_tokenSeqDom_iff {N T : ℕ} {X : Fin T → ℝ} :
    X ∈ tokenSeqDom N T ↔ ∀ t : Fin T, ∃ i : Fin N, X t = (i.1 + 1 : ℝ) := by rfl

/-- `tokenSeqDom N T` is nonempty whenever `0 < N`. -/
theorem tokenSeqDom_nonempty {N : ℕ} (hN : 0 < N) (T : ℕ) : (tokenSeqDom N T).Nonempty :=
  ⟨fun _ ↦ (1 : ℝ), fun _ ↦ ⟨⟨0, hN⟩, by simp⟩⟩

/-- Every discrete token-sequence domain `tokenSeqDom N T` is definable in every o-minimal
structure `S` on `ℝ`. -/
theorem isDefinable_tokenSeqDom (S : OMinimalStructure) (N T : ℕ) :
    S.IsDefinable (tokenSeqDom N T) := by
  have heq : tokenSeqDom N T =
      ⋂ t : Fin T, ⋃ i : Fin N, {X : Fin T → ℝ | X t = (i.1 + 1 : ℝ)} := by
    ext X; simp [tokenSeqDom_def]
  rw [heq]
  exact OMinimalStructure.IsDefinable.iInter_fin fun t ↦
    OMinimalStructure.IsDefinable.iUnion_fin fun i ↦
      OMinimalStructure.IsDefinable.coord_eq_const S t (i.1 + 1 : ℝ)

/-- Unpack the embedding matrix `E ∈ ℝ^{N × d_0}` from `θ : Fin arch.paramDim → ℝ`. -/
def transformerEmb (arch : TransformerArchitecture) (θ : Fin arch.paramDim → ℝ) :
    Matrix (Fin arch.vocabSize) (Fin (arch.width 0)) ℝ :=
  unvecMatrix (OMinimalStructure.splitLeft (OMinimalStructure.splitLeft
    (θ ∘ Fin.cast arch.paramDim_split)))

/-- Definitional expansion of `transformerEmb`. -/
lemma transformerEmb_def (arch : TransformerArchitecture) (θ : Fin arch.paramDim → ℝ) :
    transformerEmb arch θ = unvecMatrix (OMinimalStructure.splitLeft (OMinimalStructure.splitLeft
      (θ ∘ Fin.cast arch.paramDim_split))) := by rfl

/-- Unpack the parameter vector of transformer block `l : Fin arch.depth` from `θ`. -/
def transformerBlockParam (arch : TransformerArchitecture) (θ : Fin arch.paramDim → ℝ)
    (l : Fin arch.depth) :
    Fin (transformerBlockParamDim (arch.width l.castSucc) (arch.width l.succ) (arch.numHeads l)
      (arch.keyDim l) (arch.valDim l) (arch.ffDim l)) → ℝ :=
  fun i ↦ OMinimalStructure.splitRight (OMinimalStructure.splitLeft
    (θ ∘ Fin.cast arch.paramDim_split))
    (fintypeBlockEquiv (Fin arch.depth)
      (fun m ↦ transformerBlockParamDim (arch.width m.castSucc) (arch.width m.succ)
        (arch.numHeads m) (arch.keyDim m) (arch.valDim m) (arch.ffDim m))
      ⟨l, i⟩)

/-- Definitional expansion of `transformerBlockParam`. -/
lemma transformerBlockParam_def (arch : TransformerArchitecture) (θ : Fin arch.paramDim → ℝ)
    (l : Fin arch.depth) :
    transformerBlockParam arch θ l = fun i ↦ OMinimalStructure.splitRight
      (OMinimalStructure.splitLeft (θ ∘ Fin.cast arch.paramDim_split))
      (fintypeBlockEquiv (Fin arch.depth)
        (fun m ↦ transformerBlockParamDim (arch.width m.castSucc) (arch.width m.succ)
          (arch.numHeads m) (arch.keyDim m) (arch.valDim m) (arch.ffDim m))
        ⟨l, i⟩) := by rfl

/-- Unpack the linear readout parameter vector `(vec(W_out), b_out)` from `θ`. -/
def transformerReadoutParam (arch : TransformerArchitecture) (θ : Fin arch.paramDim → ℝ) :
    Fin (arch.outDim * arch.width (Fin.last arch.depth) + arch.outDim) → ℝ :=
  OMinimalStructure.splitRight (θ ∘ Fin.cast arch.paramDim_split)

/-- Definitional expansion of `transformerReadoutParam`. -/
lemma transformerReadoutParam_def (arch : TransformerArchitecture) (θ : Fin arch.paramDim → ℝ) :
    transformerReadoutParam arch θ =
      OMinimalStructure.splitRight (θ ∘ Fin.cast arch.paramDim_split) := by rfl

/-- Pack the attention, residual, and 2-layer FFN weights of one transformer block into
`Fin (transformerBlockParamDim d_prev d_curr H d_k d_v d_ff) → ℝ`. -/
def packTransformerBlockParams {d_prev d_curr H d_k d_v d_ff : ℕ}
    (W_Q W_K : Fin H → Fin d_k → Fin d_prev → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_prev → ℝ)
    (W_O : Fin d_curr → Fin (H * d_v) → ℝ)
    (W_R : Matrix (Fin d_curr) (Fin d_prev) ℝ)
    (W_1 : Matrix (Fin d_ff) (Fin d_curr) ℝ) (b_1 : Fin d_ff → ℝ)
    (W_2 : Matrix (Fin d_curr) (Fin d_ff) ℝ) (b_2 : Fin d_curr → ℝ) :
    Fin (transformerBlockParamDim d_prev d_curr H d_k d_v d_ff) → ℝ :=
  Fin.append
    (Fin.append (packMHAWeights W_Q W_K W_V W_O) (vecMatrix W_R))
    (Fin.append (Fin.append (vecMatrix W_1) b_1) (Fin.append (vecMatrix W_2) b_2)) ∘
    Fin.cast (transformerBlockParamDim_split d_prev d_curr H d_k d_v d_ff).symm

/-- Definitional expansion of `packTransformerBlockParams`. -/
lemma packTransformerBlockParams_def {d_prev d_curr H d_k d_v d_ff : ℕ}
    (W_Q W_K : Fin H → Fin d_k → Fin d_prev → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_prev → ℝ)
    (W_O : Fin d_curr → Fin (H * d_v) → ℝ)
    (W_R : Matrix (Fin d_curr) (Fin d_prev) ℝ)
    (W_1 : Matrix (Fin d_ff) (Fin d_curr) ℝ) (b_1 : Fin d_ff → ℝ)
    (W_2 : Matrix (Fin d_curr) (Fin d_ff) ℝ) (b_2 : Fin d_curr → ℝ) :
    packTransformerBlockParams W_Q W_K W_V W_O W_R W_1 b_1 W_2 b_2 =
      Fin.append
        (Fin.append (packMHAWeights W_Q W_K W_V W_O) (vecMatrix W_R))
        (Fin.append (Fin.append (vecMatrix W_1) b_1) (Fin.append (vecMatrix W_2) b_2)) ∘
        Fin.cast (transformerBlockParamDim_split d_prev d_curr H d_k d_v d_ff).symm := by rfl

/-- Pack embedding matrix `E`, per-block parameters `B`, and readout `(W_out, b_out)` into
`Fin arch.paramDim → ℝ`. -/
def packTransformerParams (arch : TransformerArchitecture)
    (E : Matrix (Fin arch.vocabSize) (Fin (arch.width 0)) ℝ)
    (B : ∀ l : Fin arch.depth,
      Fin (transformerBlockParamDim (arch.width l.castSucc) (arch.width l.succ)
        (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l)) → ℝ)
    (W_out : Matrix (Fin arch.outDim) (Fin (arch.width (Fin.last arch.depth))) ℝ)
    (b_out : Fin arch.outDim → ℝ) : Fin arch.paramDim → ℝ :=
  Fin.append
    (Fin.append (vecMatrix E) (fintypeBlockConcat (Fin arch.depth) B))
    (Fin.append (vecMatrix W_out) b_out) ∘
    Fin.cast arch.paramDim_split.symm

/-- Definitional expansion of `packTransformerParams`. -/
lemma packTransformerParams_def (arch : TransformerArchitecture)
    (E : Matrix (Fin arch.vocabSize) (Fin (arch.width 0)) ℝ)
    (B : ∀ l : Fin arch.depth,
      Fin (transformerBlockParamDim (arch.width l.castSucc) (arch.width l.succ)
        (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l)) → ℝ)
    (W_out : Matrix (Fin arch.outDim) (Fin (arch.width (Fin.last arch.depth))) ℝ)
    (b_out : Fin arch.outDim → ℝ) :
    packTransformerParams arch E B W_out b_out =
      Fin.append
        (Fin.append (vecMatrix E) (fintypeBlockConcat (Fin arch.depth) B))
        (Fin.append (vecMatrix W_out) b_out) ∘
        Fin.cast arch.paramDim_split.symm := by rfl

private lemma comp_cast_symm_cast {m n : ℕ} (h : m = n) (f : Fin m → ℝ) :
    (f ∘ Fin.cast h.symm) ∘ Fin.cast h = f :=
  funext fun _ ↦ congrArg f (Fin.ext rfl)

/-- Unpacking `transformerEmb` from `packTransformerParams` recovers `E`. -/
@[simp] theorem transformerEmb_packTransformerParams (arch : TransformerArchitecture)
    (E : Matrix (Fin arch.vocabSize) (Fin (arch.width 0)) ℝ)
    (B : ∀ l : Fin arch.depth,
      Fin (transformerBlockParamDim (arch.width l.castSucc) (arch.width l.succ)
        (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l)) → ℝ)
    (W_out : Matrix (Fin arch.outDim) (Fin (arch.width (Fin.last arch.depth))) ℝ)
    (b_out : Fin arch.outDim → ℝ) :
    transformerEmb arch (packTransformerParams arch E B W_out b_out) = E := by
  rw [transformerEmb_def, packTransformerParams_def, comp_cast_symm_cast]
  simp

/-- Unpacking `transformerBlockParam` from `packTransformerParams` recovers `B l`. -/
@[simp] theorem transformerBlockParam_packTransformerParams (arch : TransformerArchitecture)
    (E : Matrix (Fin arch.vocabSize) (Fin (arch.width 0)) ℝ)
    (B : ∀ l : Fin arch.depth,
      Fin (transformerBlockParamDim (arch.width l.castSucc) (arch.width l.succ)
        (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l)) → ℝ)
    (W_out : Matrix (Fin arch.outDim) (Fin (arch.width (Fin.last arch.depth))) ℝ)
    (b_out : Fin arch.outDim → ℝ) (l : Fin arch.depth) :
    transformerBlockParam arch (packTransformerParams arch E B W_out b_out) l = B l := by
  ext idx
  rw [transformerBlockParam_def, packTransformerParams_def, comp_cast_symm_cast]
  simp

/-- Unpacking `transformerReadoutParam` from `packTransformerParams` recovers
`Fin.append (vecMatrix W_out) b_out`. -/
@[simp] theorem transformerReadoutParam_packTransformerParams (arch : TransformerArchitecture)
    (E : Matrix (Fin arch.vocabSize) (Fin (arch.width 0)) ℝ)
    (B : ∀ l : Fin arch.depth,
      Fin (transformerBlockParamDim (arch.width l.castSucc) (arch.width l.succ)
        (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l)) → ℝ)
    (W_out : Matrix (Fin arch.outDim) (Fin (arch.width (Fin.last arch.depth))) ℝ)
    (b_out : Fin arch.outDim → ℝ) :
    transformerReadoutParam arch (packTransformerParams arch E B W_out b_out) =
      Fin.append (vecMatrix W_out) b_out := by
  rw [transformerReadoutParam_def, packTransformerParams_def, comp_cast_symm_cast]
  simp

/-- Post-attention normalized hidden state `Y^{(l+1)}` of transformer block `l`. -/
def transformerPostAttn (arch : TransformerArchitecture) (l : Fin arch.depth)
    (Z : Fin arch.seqLen → Fin (arch.width l.castSucc) → ℝ)
    (θb : Fin (transformerBlockParamDim (arch.width l.castSucc) (arch.width l.succ)
      (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l)) → ℝ) :
    Fin arch.seqLen → Fin (arch.width l.succ) → ℝ :=
  let θb' := θb ∘ Fin.cast (transformerBlockParamDim_split (arch.width l.castSucc)
    (arch.width l.succ) (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l))
  let mhaθ := OMinimalStructure.splitLeft (OMinimalStructure.splitLeft θb')
  let resθ := OMinimalStructure.splitRight (OMinimalStructure.splitLeft θb')
  let zFlat : Fin (arch.seqLen * arch.width l.castSucc) → ℝ :=
    fun m ↦ Z (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2
  let mhaOut := multiHeadAttentionFlat arch.attnScale (Fin.append zFlat mhaθ)
  fun t ↦ normLayerMap (arch.blocks₁ l) (arch.gamma₁ l) (arch.beta₁ l) arch.normEps fun o ↦
    (unvecMatrix resθ *ᵥ Z t) o + mhaOut (finProdFinEquiv (t, o))

/-- Definitional expansion of `transformerPostAttn`. -/
lemma transformerPostAttn_def (arch : TransformerArchitecture) (l : Fin arch.depth)
    (Z : Fin arch.seqLen → Fin (arch.width l.castSucc) → ℝ)
    (θb : Fin (transformerBlockParamDim (arch.width l.castSucc) (arch.width l.succ)
      (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l)) → ℝ) :
    transformerPostAttn arch l Z θb =
      let θb' := θb ∘ Fin.cast (transformerBlockParamDim_split (arch.width l.castSucc)
        (arch.width l.succ) (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l))
      fun t ↦ normLayerMap (arch.blocks₁ l) (arch.gamma₁ l) (arch.beta₁ l) arch.normEps fun o ↦
        (unvecMatrix (OMinimalStructure.splitRight (OMinimalStructure.splitLeft θb')) *ᵥ Z t) o +
          multiHeadAttentionFlat arch.attnScale
            (Fin.append (fun m ↦ Z (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2)
              (OMinimalStructure.splitLeft (OMinimalStructure.splitLeft θb')))
            (finProdFinEquiv (t, o)) := by rfl

/-- Single transformer block forward map `Z^{(l)} ↦ Z^{(l+1)}` combining MHA + residual +
normalization followed by a 2-layer FFN + residual + normalization. -/
def transformerBlockEval (arch : TransformerArchitecture) (l : Fin arch.depth)
    (Z : Fin arch.seqLen → Fin (arch.width l.castSucc) → ℝ)
    (θb : Fin (transformerBlockParamDim (arch.width l.castSucc) (arch.width l.succ)
      (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l)) → ℝ) :
    Fin arch.seqLen → Fin (arch.width l.succ) → ℝ :=
  let Y := transformerPostAttn arch l Z θb
  let θb' := θb ∘ Fin.cast (transformerBlockParamDim_split (arch.width l.castSucc)
    (arch.width l.succ) (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l))
  let ff1θ := OMinimalStructure.splitLeft (OMinimalStructure.splitRight θb')
  let ff2θ := OMinimalStructure.splitRight (OMinimalStructure.splitRight θb')
  fun t ↦ normLayerMap (arch.blocks₂ l) (arch.gamma₂ l) (arch.beta₂ l) arch.normEps fun o ↦
    Y t o + affineLayerParamEval
      (coordwiseActivation (arch.act l) (arch.ffDim l) (affineLayerParamEval (Y t) ff1θ))
      ff2θ o

/-- Definitional expansion of `transformerBlockEval`. -/
lemma transformerBlockEval_def (arch : TransformerArchitecture) (l : Fin arch.depth)
    (Z : Fin arch.seqLen → Fin (arch.width l.castSucc) → ℝ)
    (θb : Fin (transformerBlockParamDim (arch.width l.castSucc) (arch.width l.succ)
      (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l)) → ℝ) :
    transformerBlockEval arch l Z θb =
      let Y := transformerPostAttn arch l Z θb
      let θb' := θb ∘ Fin.cast (transformerBlockParamDim_split (arch.width l.castSucc)
        (arch.width l.succ) (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l))
      fun t ↦ normLayerMap (arch.blocks₂ l) (arch.gamma₂ l) (arch.beta₂ l) arch.normEps fun o ↦
        Y t o + affineLayerParamEval
          (coordwiseActivation (arch.act l) (arch.ffDim l)
            (affineLayerParamEval (Y t)
              (OMinimalStructure.splitLeft (OMinimalStructure.splitRight θb'))))
          (OMinimalStructure.splitRight (OMinimalStructure.splitRight θb')) o := by rfl

/-- Evaluating `transformerBlockEval` on packed block weights recovers the explicit MHA +
residual + post-LN + 2-layer FFN + post-LN equations from Corollary 4.15. -/
theorem transformerBlockEval_pack (arch : TransformerArchitecture) (l : Fin arch.depth)
    (Z : Fin arch.seqLen → Fin (arch.width l.castSucc) → ℝ)
    (W_Q W_K : Fin (arch.numHeads l) → Fin (arch.keyDim l) → Fin (arch.width l.castSucc) → ℝ)
    (W_V : Fin (arch.numHeads l) → Fin (arch.valDim l) → Fin (arch.width l.castSucc) → ℝ)
    (W_O : Fin (arch.width l.succ) → Fin (arch.numHeads l * arch.valDim l) → ℝ)
    (W_R : Matrix (Fin (arch.width l.succ)) (Fin (arch.width l.castSucc)) ℝ)
    (W_1 : Matrix (Fin (arch.ffDim l)) (Fin (arch.width l.succ)) ℝ) (b_1 : Fin (arch.ffDim l) → ℝ)
    (W_2 : Matrix (Fin (arch.width l.succ)) (Fin (arch.ffDim l)) ℝ)
    (b_2 : Fin (arch.width l.succ) → ℝ) :
    let Y := fun t ↦ normLayerMap (arch.blocks₁ l) (arch.gamma₁ l) (arch.beta₁ l) arch.normEps
      fun o ↦ (W_R *ᵥ Z t) o + multiHeadAttention arch.attnScale Z W_Q W_K W_V W_O t o
    transformerBlockEval arch l Z
      (packTransformerBlockParams W_Q W_K W_V W_O W_R W_1 b_1 W_2 b_2) =
      fun t ↦ normLayerMap (arch.blocks₂ l) (arch.gamma₂ l) (arch.beta₂ l) arch.normEps fun o ↦
        Y t o + (W_2 *ᵥ coordwiseActivation (arch.act l) (arch.ffDim l) (W_1 *ᵥ Y t + b_1) +
          b_2) o := by
  intro Y
  have hY : transformerPostAttn arch l Z
      (packTransformerBlockParams W_Q W_K W_V W_O W_R W_1 b_1 W_2 b_2) = Y := by
    rw [transformerPostAttn_def, packTransformerBlockParams_def, comp_cast_symm_cast]
    funext t
    congr 1; funext o
    simp only [OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append,
      unvecMatrix_vecMatrix, multiHeadAttentionFlat_append_pack]
  rw [transformerBlockEval_def, hY, packTransformerBlockParams_def, comp_cast_symm_cast]
  simp only [OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append,
    affineLayerParamEval_append]

/-- Hidden token sequence representation `Z^{(k)} ∈ ℝ^{T × d_k}` (`0 ≤ k ≤ L`) of a transformer.
-/
def transformerState (arch : TransformerArchitecture) (X : Fin arch.seqLen → ℝ)
    (θ : Fin arch.paramDim → ℝ) :
    ∀ k : Fin (arch.depth + 1), Fin arch.seqLen → Fin (arch.width k) → ℝ :=
  Fin.induction
    (fun t ↦
      embeddingLayerMap (Fin.append ![X t] (vecMatrix (transformerEmb arch θ))) + arch.posEnc t)
    fun l prev ↦ transformerBlockEval arch l prev (transformerBlockParam arch θ l)

/-- Definitional expansion of `transformerState`. -/
lemma transformerState_def (arch : TransformerArchitecture) (X : Fin arch.seqLen → ℝ)
    (θ : Fin arch.paramDim → ℝ) (k : Fin (arch.depth + 1)) :
    transformerState arch X θ k =
      Fin.induction
        (motive := fun m : Fin (arch.depth + 1) ↦ Fin arch.seqLen → Fin (arch.width m) → ℝ)
        (fun t ↦
          embeddingLayerMap (Fin.append ![X t] (vecMatrix (transformerEmb arch θ))) +
            arch.posEnc t)
        (fun l prev ↦ transformerBlockEval arch l prev (transformerBlockParam arch θ l)) k := by
  rfl

/-- Base step `Z^{(0)}_t = Emb(X_t, E) + PE(t)` of the transformer hidden-state recurrence. -/
@[simp] theorem transformerState_zero (arch : TransformerArchitecture) (X : Fin arch.seqLen → ℝ)
    (θ : Fin arch.paramDim → ℝ) :
    transformerState arch X θ 0 = fun t ↦
      embeddingLayerMap (Fin.append ![X t] (vecMatrix (transformerEmb arch θ))) + arch.posEnc t :=
  Fin.induction_zero _ _

/-- On discrete tokens `X t = (i t).1 + 1`, `transformerState` at layer `0` agrees with exact table
lookup `E (i t) + PE t`. -/
theorem transformerState_zero_of_tokens (arch : TransformerArchitecture) (i : Fin arch.seqLen →
    Fin arch.vocabSize) (θ : Fin arch.paramDim → ℝ) (t : Fin arch.seqLen) :
    transformerState arch (fun s ↦ ((i s).1 + 1 : ℝ)) θ 0 t =
      embeddingLayerEval (i t) (transformerEmb arch θ) + arch.posEnc t := by
  rw [transformerState_zero]
  dsimp only
  rw [← packEmbeddingInput_def, embeddingLayerMap_pack]

/-- Inductive step `Z^{(l+1)} = Block_l(Z^{(l)}, θ_l)` of the transformer recurrence. -/
@[simp] theorem transformerState_succ (arch : TransformerArchitecture) (X : Fin arch.seqLen → ℝ)
    (θ : Fin arch.paramDim → ℝ) (l : Fin arch.depth) :
    transformerState arch X θ l.succ =
      transformerBlockEval arch l (transformerState arch X θ l.castSucc)
        (transformerBlockParam arch θ l) :=
  Fin.induction_succ _ _ l

/-- Forward pass `f_θ(X) = flatten(Z^{(L)} W_out^T + 1_T b_out^T) ∈ ℝ^{T * d_out}` of a fixed
post-LN transformer. -/
def transformerEval (arch : TransformerArchitecture) (X : Fin arch.seqLen → ℝ)
    (θ : Fin arch.paramDim → ℝ) : Fin (arch.seqLen * arch.outDim) → ℝ :=
  fun m ↦
    let p := finProdFinEquiv.symm m
    affineLayerParamEval (transformerState arch X θ (Fin.last arch.depth) p.1)
      (transformerReadoutParam arch θ) p.2

/-- Definitional expansion of `transformerEval`. -/
lemma transformerEval_def (arch : TransformerArchitecture) (X : Fin arch.seqLen → ℝ)
    (θ : Fin arch.paramDim → ℝ) :
    transformerEval arch X θ = fun m ↦
      let p := finProdFinEquiv.symm m
      affineLayerParamEval (transformerState arch X θ (Fin.last arch.depth) p.1)
        (transformerReadoutParam arch θ) p.2 := by rfl

/-- Evaluating `transformerEval` at `(t, o)` on packed parameters recovers
`(W_out *ᵥ Z^{(L)}_t + b_out)_o`. -/
@[simp] theorem transformerEval_pack_apply_equiv (arch : TransformerArchitecture)
    (X : Fin arch.seqLen → ℝ)
    (E : Matrix (Fin arch.vocabSize) (Fin (arch.width 0)) ℝ)
    (B : ∀ l : Fin arch.depth,
      Fin (transformerBlockParamDim (arch.width l.castSucc) (arch.width l.succ)
        (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l)) → ℝ)
    (W_out : Matrix (Fin arch.outDim) (Fin (arch.width (Fin.last arch.depth))) ℝ)
    (b_out : Fin arch.outDim → ℝ) (t : Fin arch.seqLen) (o : Fin arch.outDim) :
    transformerEval arch X (packTransformerParams arch E B W_out b_out) (finProdFinEquiv (t, o)) =
      (W_out *ᵥ transformerState arch X (packTransformerParams arch E B W_out b_out)
        (Fin.last arch.depth) t + b_out) o := by
  rw [transformerEval_def]
  simp only [Equiv.symm_apply_apply, transformerReadoutParam_packTransformerParams,
    affineLayerParamEval_append]

private lemma isDefinableMap_transformerBlockStep {S : OMinimalStructure}
    (hExp : Real.expOMinimalStructure ≤ S) (arch : TransformerArchitecture) (l : Fin arch.depth)
    (hσ : S.IsDefinableFun Set.univ (fun t : Fin 1 → ℝ ↦ arch.act l (t 0)))
    {p : ℕ} {U : Set (Fin p → ℝ)} (hU : S.IsDefinable U)
    {Z : (Fin p → ℝ) → Fin arch.seqLen → Fin (arch.width l.castSucc) → ℝ}
    (hZ : ∀ t j, S.IsDefinableFun U (fun z ↦ Z z t j))
    {θb : (Fin p → ℝ) → Fin (transformerBlockParamDim (arch.width l.castSucc)
      (arch.width l.succ) (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l)) → ℝ}
    (hθb : S.IsDefinableMap U θb) :
    ∀ t o, S.IsDefinableFun U (fun z ↦ transformerBlockEval arch l (Z z) (θb z) t o) := by
  let θb' := fun z ↦ θb z ∘ Fin.cast (transformerBlockParamDim_split (arch.width l.castSucc)
    (arch.width l.succ) (arch.numHeads l) (arch.keyDim l) (arch.valDim l) (arch.ffDim l))
  have hmhaθ : S.IsDefinableMap U
      (fun z ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitLeft (θb' z))) :=
    ⟨hU, fun _ ↦ hθb.2 _⟩
  have hresMap : S.IsDefinableMap U
      (fun z ↦ OMinimalStructure.splitRight (OMinimalStructure.splitLeft (θb' z))) :=
    ⟨hU, fun _ ↦ hθb.2 _⟩
  have hresθ : ∀ (o : Fin (arch.width l.succ)) (j : Fin (arch.width l.castSucc)),
      S.IsDefinableFun U (fun z ↦ unvecMatrix
        (OMinimalStructure.splitRight (OMinimalStructure.splitLeft (θb' z))) o j) :=
    fun o j ↦ (hresMap.2 (finProdFinEquiv (o, j))).congr fun _ _ ↦ (unvecMatrix_apply _ o j).symm
  have hff1θ : S.IsDefinableMap U
      (fun z ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight (θb' z))) :=
    ⟨hU, fun _ ↦ hθb.2 _⟩
  have hff2θ : S.IsDefinableMap U
      (fun z ↦ OMinimalStructure.splitRight (OMinimalStructure.splitRight (θb' z))) :=
    ⟨hU, fun _ ↦ hθb.2 _⟩
  have hZflat : S.IsDefinableMap U (fun z (m : Fin (arch.seqLen * arch.width l.castSucc)) ↦
      Z z (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2) :=
    ⟨hU, fun m ↦ hZ (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2⟩
  have hMHA : S.IsDefinableMap Set.univ
      (multiHeadAttentionFlat (N := arch.seqLen) (H := arch.numHeads l)
        (d_in := arch.width l.castSucc) (d_k := arch.keyDim l) (d_v := arch.valDim l)
        (d_out := arch.width l.succ) arch.attnScale) :=
    isDefinableMap_of_le hExp
      (isDefinableMap_multiHeadAttentionFlat arch.seqLen_pos (arch.keyDim_pos l) arch.attnScale)
  have hNorm1 : S.IsDefinableMap Set.univ
      (normLayerMap (arch.blocks₁ l) (arch.gamma₁ l) (arch.beta₁ l) arch.normEps) :=
    (norm_layer_definable (arch.blocks₁_part l) (arch.gamma₁ l) (arch.beta₁ l)
      arch.normEps_pos).2.2 S
  have hNorm2 : S.IsDefinableMap Set.univ
      (normLayerMap (arch.blocks₂ l) (arch.gamma₂ l) (arch.beta₂ l) arch.normEps) :=
    (norm_layer_definable (arch.blocks₂_part l) (arch.gamma₂ l) (arch.beta₂ l)
      arch.normEps_pos).2.2 S
  have hAff1 := (affine_layer_definable (arch.width l.succ) (arch.ffDim l)).2.2.2 S
  have hAff2 := (affine_layer_definable (arch.ffDim l) (arch.width l.succ)).2.2.2 S
  have hAct : S.IsDefinableMap Set.univ (coordwiseActivation (arch.act l) (arch.ffDim l)) :=
    isDefinableMap_coordwiseActivation_univ (arch.ffDim l) hσ
  have hY : ∀ t o, S.IsDefinableFun U (fun z ↦ transformerPostAttn arch l (Z z) (θb z) t o) := by
    intro t o
    have hPre : S.IsDefinableMap U (fun z o' ↦
        (unvecMatrix (OMinimalStructure.splitRight (OMinimalStructure.splitLeft (θb' z))) *ᵥ
          Z z t) o' +
          multiHeadAttentionFlat arch.attnScale
            (Fin.append (fun m ↦ Z z (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2)
              (OMinimalStructure.splitLeft (OMinimalStructure.splitLeft (θb' z))))
            (finProdFinEquiv (t, o'))) := by
      refine ⟨hU, fun o' ↦ ?_⟩
      have hres : S.IsDefinableFun U (fun z ↦
          ∑ j : Fin (arch.width l.castSucc),
            unvecMatrix (OMinimalStructure.splitRight (OMinimalStructure.splitLeft (θb' z)))
              o' j * Z z t j) :=
        isDefinableFun_sum Finset.univ hU fun j _ ↦ (hresθ o' j).mul (hZ t j)
      have hmha := (hMHA.2 (finProdFinEquiv (t, o'))).comp_map
        (isDefinableMap_finAppend hZflat hmhaθ) (Set.mapsTo_univ _ _)
      exact hres.add hmha
    exact ((hNorm1.2 o).comp_map hPre (Set.mapsTo_univ _ _)).congr fun _ _ ↦ rfl
  intro t o
  have hYrow : S.IsDefinableMap U (fun z ↦ transformerPostAttn arch l (Z z) (θb z) t) :=
    ⟨hU, fun o' ↦ hY t o'⟩
  have hHid : S.IsDefinableMap U (fun z ↦
      affineLayerParamEval (transformerPostAttn arch l (Z z) (θb z) t)
        (OMinimalStructure.splitLeft (OMinimalStructure.splitRight (θb' z)))) :=
    isDefinableMap_congr (hAff1.comp (isDefinableMap_finAppend hYrow hff1θ) (Set.mapsTo_univ _ _))
      fun _ _ ↦ by
        dsimp only [Function.comp_apply]
        rw [affineLayerMap_def, OMinimalStructure.splitLeft_append,
          OMinimalStructure.splitRight_append]
  have hFF2 : S.IsDefinableMap U (fun z ↦
      affineLayerParamEval
        (coordwiseActivation (arch.act l) (arch.ffDim l)
          (affineLayerParamEval (transformerPostAttn arch l (Z z) (θb z) t)
            (OMinimalStructure.splitLeft (OMinimalStructure.splitRight (θb' z)))))
        (OMinimalStructure.splitRight (OMinimalStructure.splitRight (θb' z)))) :=
    isDefinableMap_congr
      (hAff2.comp (isDefinableMap_finAppend (hAct.comp hHid (Set.mapsTo_univ _ _)) hff2θ)
        (Set.mapsTo_univ _ _))
      fun _ _ ↦ by
        dsimp only [Function.comp_apply]
        rw [affineLayerMap_def, OMinimalStructure.splitLeft_append,
          OMinimalStructure.splitRight_append]
  have hPre2 : S.IsDefinableMap U (fun z o' ↦
      transformerPostAttn arch l (Z z) (θb z) t o' +
        affineLayerParamEval
          (coordwiseActivation (arch.act l) (arch.ffDim l)
            (affineLayerParamEval (transformerPostAttn arch l (Z z) (θb z) t)
              (OMinimalStructure.splitLeft (OMinimalStructure.splitRight (θb' z)))))
          (OMinimalStructure.splitRight (OMinimalStructure.splitRight (θb' z))) o') :=
    ⟨hU, fun o' ↦ (hY t o').add (hFF2.2 o')⟩
  exact ((hNorm2.2 o).comp_map hPre2 (Set.mapsTo_univ _ _)).congr fun _ _ ↦ rfl

/-- Joint definability of `transformerEval` in inputs and parameters over any o-minimal structure
`S` expanding `Real.expOMinimalStructure` in which every block activation `arch.act l` is
`S`-definable on `ℝ`. -/
theorem transformer_definable {S : OMinimalStructure} (hExp : Real.expOMinimalStructure ≤ S)
    (arch : TransformerArchitecture)
    (hσ : ∀ l : Fin arch.depth, S.IsDefinableFun Set.univ (fun t : Fin 1 → ℝ ↦ arch.act l (t 0))) :
    S.IsDefinableMap Set.univ (fun z : Fin (arch.seqLen + arch.paramDim) → ℝ ↦
      transformerEval arch (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)) := by
  have hU := OMinimalStructure.IsDefinable.univ S (arch.seqLen + arch.paramDim)
  have hRight := isDefinableMap_splitRight S hU
  have hEmb : S.IsDefinableMap Set.univ
      (embeddingLayerMap (N := arch.vocabSize) (d := arch.width 0)) :=
    (embedding_layer_definable_univ arch.vocabSize (arch.width 0)).2.2 S
  have hEmbVec : S.IsDefinableMap Set.univ (fun z : Fin (arch.seqLen + arch.paramDim) → ℝ ↦
      OMinimalStructure.splitLeft (OMinimalStructure.splitLeft
        (OMinimalStructure.splitRight z ∘ Fin.cast arch.paramDim_split))) :=
    ⟨hU, fun _ ↦ hRight.2 _⟩
  have hState : ∀ (k : Fin (arch.depth + 1)) (t : Fin arch.seqLen) (j : Fin (arch.width k)),
      S.IsDefinableFun Set.univ (fun z : Fin (arch.seqLen + arch.paramDim) → ℝ ↦
        transformerState arch (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)
          k t j) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      intro t j
      have hEmbIn : S.IsDefinableMap Set.univ (fun z : Fin (arch.seqLen + arch.paramDim) → ℝ ↦
          Fin.append ![OMinimalStructure.splitLeft z t]
            (vecMatrix (transformerEmb arch (OMinimalStructure.splitRight z)))) := by
        refine isDefinableMap_finAppend ⟨hU, fun i ↦ ?_⟩ ⟨hU, fun m ↦ ?_⟩
        · fin_cases i; exact (isDefinableMap_splitLeft S hU).2 t
        · exact (hEmbVec.2 m).congr fun z _ ↦ by
            dsimp only
            rw [transformerEmb_def, vecMatrix_unvecMatrix]
      have h0 := ((hEmb.2 j).comp_map hEmbIn (Set.mapsTo_univ _ _)).add
        (OMinimalStructure.IsDefinableFun.const hU (arch.posEnc t j))
      exact h0.congr fun z _ ↦ by rw [transformerState_zero]; rfl
    | succ l ih =>
      have hθb : S.IsDefinableMap Set.univ (fun z : Fin (arch.seqLen + arch.paramDim) → ℝ ↦
          transformerBlockParam arch (OMinimalStructure.splitRight z) l) :=
        ⟨hU, fun _ ↦ hRight.2 _⟩
      intro t o
      exact (isDefinableMap_transformerBlockStep hExp arch l (hσ l) hU ih hθb t o).congr
        fun z _ ↦ (congrFun (congrFun (transformerState_succ arch _ _ l) t) o).symm
  have hAffOut := (affine_layer_definable (arch.width (Fin.last arch.depth)) arch.outDim).2.2.2 S
  have hRead : S.IsDefinableMap Set.univ (fun z : Fin (arch.seqLen + arch.paramDim) → ℝ ↦
      transformerReadoutParam arch (OMinimalStructure.splitRight z)) :=
    ⟨hU, fun _ ↦ hRight.2 _⟩
  refine ⟨hU, fun m ↦ ?_⟩
  let p := finProdFinEquiv.symm m
  have hRow : S.IsDefinableMap Set.univ (fun z : Fin (arch.seqLen + arch.paramDim) → ℝ ↦
      transformerState arch (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)
        (Fin.last arch.depth) p.1) :=
    ⟨hU, fun j ↦ hState (Fin.last arch.depth) p.1 j⟩
  exact ((hAffOut.2 p.2).comp_map (isDefinableMap_finAppend hRow hRead)
    (Set.mapsTo_univ _ _)).congr fun _ _ ↦ by
      dsimp only [Function.comp_apply]
      rw [affineLayerMap_def, OMinimalStructure.splitLeft_append,
        OMinimalStructure.splitRight_append, transformerEval_def]

/-- **Corollary 4.15 (Global `ℝ_{an,exp}` Definability of Fixed Transformers).** Every fixed
finite post-LN transformer with modern scalar activations is jointly definable on all of
`ℝ^T × ℝ^P` in `Real.anExpOMinimalStructure`. -/
theorem transformer_definable_anExp (arch : TransformerArchitecture)
    (hσ : ∀ l : Fin arch.depth, IsModernScalarActivation (arch.act l)) :
    Real.anExpOMinimalStructure.IsDefinableMap Set.univ
      (fun z : Fin (arch.seqLen + arch.paramDim) → ℝ ↦
        transformerEval arch (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)) :=
  transformer_definable Real.expOMinimalStructure_le_anExp arch
    fun l ↦ (hσ l).isDefinableFun_anExp

/-- **Corollary 4.15 (Discrete Token-Domain `ℝ_{an,exp}` Definability of Fixed Transformers).**
Restricted to `{1, ..., N}^T × ℝ^P`, `transformerEval` is jointly definable in
`Real.anExpOMinimalStructure`. -/
theorem transformer_definable_anExp_tokenSeqDom (arch : TransformerArchitecture)
    (hσ : ∀ l : Fin arch.depth, IsModernScalarActivation (arch.act l)) :
    Real.anExpOMinimalStructure.IsDefinableMap
      (jointDomain (tokenSeqDom arch.vocabSize arch.seqLen) Set.univ)
      (fun z : Fin (arch.seqLen + arch.paramDim) → ℝ ↦
        transformerEval arch (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)) :=
  isDefinableMap_mono (transformer_definable_anExp arch hσ)
    (isDefinable_jointDomain
      (isDefinable_tokenSeqDom Real.anExpOMinimalStructure arch.vocabSize arch.seqLen)
      (OMinimalStructure.IsDefinable.univ Real.anExpOMinimalStructure arch.paramDim))
    (Set.subset_univ _)

/-- **Corollary 4.15 (Transformer Binary Classification Sample Complexity).** Every fixed finite
post-LN transformer with modern scalar activations has finite VC binary-classification sample
complexity at any fixed output coordinate `idx : Fin (arch.seqLen * arch.outDim)`. -/
theorem transformer_sample_complexity_classification (arch : TransformerArchitecture)
    (hσ : ∀ l : Fin arch.depth, IsModernScalarActivation (arch.act l))
    (idx : Fin (arch.seqLen * arch.outDim)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (P : Measure ((Fin arch.seqLen → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)))
        [IsProbabilityMeasure P]
        {N : ℕ} (_ : 0 < N)
        {Z : Fin N → Ω → (Fin arch.seqLen → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)}
        (_ : ∀ i, Measurable (Z i))
        (_ : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ)
        (_ : ProbabilityTheory.iIndepFun Z μ)
        {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 →
        classificationSampleConst * (K + Real.log (1 / δ)) / ε ^ 2 ≤ (N : ℝ) →
        1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ : Fin arch.paramDim → ℝ, r =
          |∫ p, zeroOneAgree (posIndicator (transformerEval arch p.1 θ idx)) p.2.1 ∂P -
            (1 / (N : ℝ)) * ∑ i : Fin N,
              zeroOneAgree (posIndicator (transformerEval arch (Z i ω).1 θ idx)) (Z i ω).2.1|} ≤
          ε} :=
  definable_scalar_classification_sample_complexity
    (fun X θ ↦ transformerEval arch X θ idx) ((transformer_definable_anExp arch hσ).2 idx)

/-- **Corollary 4.15 (Transformer Regression Sample Complexity).** Every fixed finite post-LN
transformer with modern scalar activations has finite regression sample complexity against any
`ℝ_{an,exp}`-definable `[0, 1]`-valued loss `ℓ`. -/
theorem transformer_sample_complexity_regression (arch : TransformerArchitecture)
    (hσ : ∀ l : Fin arch.depth, IsModernScalarActivation (arch.act l))
    {ℓ : (Fin (arch.seqLen * arch.outDim) → ℝ) → (Fin (arch.seqLen * arch.outDim) → ℝ) → ℝ}
    (hℓ : Real.anExpOMinimalStructure.IsDefinableFun Set.univ
      (fun z : Fin (arch.seqLen * arch.outDim + arch.seqLen * arch.outDim) → ℝ ↦
        ℓ (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)))
    (hℓ01 : ∀ y₁ y₂, ℓ y₁ y₂ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ]
      (P : Measure ((Fin arch.seqLen → ℝ) × (Fin (arch.seqLen * arch.outDim) → ℝ)))
      [IsProbabilityMeasure P] {N : ℕ}, 0 < N →
      ∀ {Z : Fin N → Ω → (Fin arch.seqLen → ℝ) × (Fin (arch.seqLen * arch.outDim) → ℝ)},
        (∀ i, Measurable (Z i)) → (∀ i, ProbabilityTheory.HasLaw (Z i) P μ) →
        ProbabilityTheory.iIndepFun Z μ →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 →
        regressionSampleConst * (K * (Real.log (K / ε)) ^ 2 + Real.log (1 / δ)) / ε ^ 2 ≤
          (N : ℝ) →
        1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ : Fin arch.paramDim → ℝ,
          r = |∫ q, ℓ (transformerEval arch q.1 θ) q.2 ∂P -
            (1 / (N : ℝ)) * ∑ i : Fin N,
              ℓ (transformerEval arch (Z i ω).1 θ) (Z i ω).2|} ≤ ε} :=
  definable_map_regression_sample_complexity Real.anExpOMinimalStructure
    (transformer_definable_anExp arch hσ) hℓ hℓ01

/-! ### 4. Joint Non-Degenerate Domain Witnesses -/

/-- Clipped squared loss `min 1 (∑ i, (y₁ i - y₂ i)^2)` taking values in `[0, 1]`. -/
def clippedSquaredLoss {m : ℕ} (y₁ y₂ : Fin m → ℝ) : ℝ :=
  min 1 (∑ i : Fin m, (y₁ i - y₂ i) ^ 2)

/-- Definitional expansion of `clippedSquaredLoss`. -/
lemma clippedSquaredLoss_def {m : ℕ} (y₁ y₂ : Fin m → ℝ) :
    clippedSquaredLoss y₁ y₂ = min 1 (∑ i : Fin m, (y₁ i - y₂ i) ^ 2) := by rfl

/-- Nonnegativity of `clippedSquaredLoss`. -/
theorem clippedSquaredLoss_nonneg {m : ℕ} (y₁ y₂ : Fin m → ℝ) : 0 ≤ clippedSquaredLoss y₁ y₂ :=
  le_min zero_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Upper bound `clippedSquaredLoss y₁ y₂ ≤ 1`. -/
theorem clippedSquaredLoss_le_one {m : ℕ} (y₁ y₂ : Fin m → ℝ) : clippedSquaredLoss y₁ y₂ ≤ 1 :=
  min_le_left _ _

/-- Range inclusion `clippedSquaredLoss y₁ y₂ ∈ [0, 1]`. -/
theorem clippedSquaredLoss_mem_Icc {m : ℕ} (y₁ y₂ : Fin m → ℝ) :
    clippedSquaredLoss y₁ y₂ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨clippedSquaredLoss_nonneg y₁ y₂, clippedSquaredLoss_le_one y₁ y₂⟩

/-- Self-evaluation of `clippedSquaredLoss` vanishes. -/
@[simp] theorem clippedSquaredLoss_self {m : ℕ} (y : Fin m → ℝ) :
    clippedSquaredLoss y y = 0 := by
  simp [clippedSquaredLoss_def]

/-- `clippedSquaredLoss` is definable in every o-minimal structure `S` on `ℝ` (and hence in
`Real.anExpOMinimalStructure`). -/
theorem clippedSquaredLoss_definable (S : OMinimalStructure) (m : ℕ) :
    S.IsDefinableFun Set.univ (fun z : Fin (m + m) → ℝ ↦
      clippedSquaredLoss (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)) := by
  have hU := OMinimalStructure.IsDefinable.univ S (m + m)
  have hSum : S.IsDefinableFun Set.univ (fun z : Fin (m + m) → ℝ ↦
      ∑ i : Fin m, (OMinimalStructure.splitLeft z i - OMinimalStructure.splitRight z i) ^ 2) :=
    isDefinableFun_sum Finset.univ hU fun i _ ↦ by
      have hd := (OMinimalStructure.IsDefinableFun.proj hU (Fin.castAdd m i)).sub
        (OMinimalStructure.IsDefinableFun.proj hU (Fin.natAdd m i))
      exact (hd.mul hd).congr fun _ _ ↦ (sq _).symm
  exact ((OMinimalStructure.IsDefinableFun.const hU 1).inf hSum).congr fun _ _ ↦ rfl

/-- Joint non-degenerate domain witness for MLPs: a 2-hidden-layer MLP (`L = 2`, widths
`![2, 3, 2, 1]`, mixed activations `![reluActivation, sigmoidActivation]`) with `20` trainable
parameters, strictly distinct outputs across parameter vectors, joint `ℝ_{an,exp}`-definability,
and both classification and `clippedSquaredLoss` regression sample complexity guarantees. -/
theorem mlp_nontrivial_witness :
    let d : Fin 4 → ℕ := ![2, 3, 2, 1]
    let σ : Fin 2 → ℝ → ℝ := ![reluActivation, sigmoidActivation]
    let idx0 : Fin (d (Fin.last 3)) := ⟨0, by decide⟩
    mlpParamDim 2 d = 20 ∧
      (∃ (x : Fin (d 0) → ℝ) (θ₁ θ₂ : Fin (mlpParamDim 2 d) → ℝ),
        mlpEval 2 d σ x θ₁ idx0 ≠ mlpEval 2 d σ x θ₂ idx0) ∧
      (∀ l : Fin 2, IsModernScalarActivation (σ l)) ∧
      Real.anExpOMinimalStructure.IsDefinableMap Set.univ
        (fun z : Fin (d 0 + mlpParamDim 2 d) → ℝ ↦
          mlpEval 2 d σ (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)) ∧
      (∃ K : ℝ, 0 < K ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          (P : Measure ((Fin (d 0) → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)))
          [IsProbabilityMeasure P] {N : ℕ}, 0 < N →
          ∀ {Z : Fin N → Ω → (Fin (d 0) → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)},
            (∀ i, Measurable (Z i)) → (∀ i, ProbabilityTheory.HasLaw (Z i) P μ) →
            ProbabilityTheory.iIndepFun Z μ →
            ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 →
            classificationSampleConst * (K + Real.log (1 / δ)) / ε ^ 2 ≤ (N : ℝ) →
            1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ : Fin (mlpParamDim 2 d) → ℝ, r =
              |∫ p, zeroOneAgree (posIndicator (mlpEval 2 d σ p.1 θ idx0)) p.2.1 ∂P -
                (1 / (N : ℝ)) * ∑ i : Fin N,
                  zeroOneAgree (posIndicator (mlpEval 2 d σ (Z i ω).1 θ idx0)) (Z i ω).2.1|} ≤
              ε}) ∧
      (∃ K : ℝ, 0 < K ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          (P : Measure ((Fin (d 0) → ℝ) × (Fin (d (Fin.last 3)) → ℝ)))
          [IsProbabilityMeasure P] {N : ℕ}, 0 < N →
          ∀ {Z : Fin N → Ω → (Fin (d 0) → ℝ) × (Fin (d (Fin.last 3)) → ℝ)},
            (∀ i, Measurable (Z i)) → (∀ i, ProbabilityTheory.HasLaw (Z i) P μ) →
            ProbabilityTheory.iIndepFun Z μ →
            ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 →
            regressionSampleConst * (K * (Real.log (K / ε)) ^ 2 + Real.log (1 / δ)) / ε ^ 2 ≤
              (N : ℝ) →
            1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ : Fin (mlpParamDim 2 d) → ℝ, r =
              |∫ q, clippedSquaredLoss (mlpEval 2 d σ q.1 θ) q.2 ∂P -
                (1 / (N : ℝ)) * ∑ i : Fin N,
                  clippedSquaredLoss (mlpEval 2 d σ (Z i ω).1 θ) (Z i ω).2|} ≤ ε}) := by
  intro d σ idx0
  have hdim : mlpParamDim 2 d = 20 := by decide
  have hσ : ∀ l : Fin 2, IsModernScalarActivation (σ l) := fun l ↦ by
    fin_cases l
    · exact isModernScalarActivation_relu
    · exact isModernScalarActivation_sigmoid
  let θ₁ : Fin (mlpParamDim 2 d) → ℝ := packMLPParams 2 d (fun _ ↦ 0) (fun _ _ ↦ 0)
  let θ₂ : Fin (mlpParamDim 2 d) → ℝ :=
    packMLPParams 2 d (fun _ ↦ 0) (fun l _ ↦ if l = Fin.last 2 then 1 else 0)
  have hne : mlpEval 2 d σ 0 θ₁ idx0 ≠ mlpEval 2 d σ 0 θ₂ idx0 := by
    have h1 : mlpEval 2 d σ 0 θ₁ idx0 = 0 := by
      simp [θ₁, mlpEval_packMLPParams]
    have h2 : mlpEval 2 d σ 0 θ₂ idx0 = 1 := by
      simp [θ₂, mlpEval_packMLPParams]
    rw [h1, h2]; norm_num
  exact ⟨hdim, ⟨0, θ₁, θ₂, hne⟩, hσ, mlp_definable_anExp 2 d σ hσ,
    mlp_sample_complexity_classification 2 d σ hσ idx0,
    mlp_sample_complexity_regression 2 d σ hσ
      (clippedSquaredLoss_definable Real.anExpOMinimalStructure _) clippedSquaredLoss_mem_Icc⟩

/-- Input-separation witness for 2-hidden-layer MLPs (`L = 2`, widths `![2, 3, 2, 1]`,
`![eluActivation 0, sigmoidActivation]` where `ELU_0(x) = max(x, 0)`), exhibiting a fixed
parameter vector `θ₀` separating `![-1, -1]` from `![1, 1]` jointly with definability and sample
complexity guarantees. -/
theorem mlp_input_separation_witness :
    let d : Fin 4 → ℕ := ![2, 3, 2, 1]
    let σ : Fin 2 → ℝ → ℝ := ![eluActivation 0, sigmoidActivation]
    let idx0 : Fin (d (Fin.last 3)) := ⟨0, by decide⟩
    let xNeg : Fin (d 0) → ℝ := fun i ↦ (![-1, -1] : Fin 2 → ℝ) ⟨i.1, i.2⟩
    let xPos : Fin (d 0) → ℝ := fun i ↦ (![1, 1] : Fin 2 → ℝ) ⟨i.1, i.2⟩
    mlpParamDim 2 d = 20 ∧
      (∃ θ : Fin (mlpParamDim 2 d) → ℝ, mlpEval 2 d σ xNeg θ idx0 ≠ mlpEval 2 d σ xPos θ idx0) ∧
      (∀ l : Fin 2, IsModernScalarActivation (σ l)) ∧
      Real.anExpOMinimalStructure.IsDefinableMap Set.univ
        (fun z : Fin (d 0 + mlpParamDim 2 d) → ℝ ↦
          mlpEval 2 d σ (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)) ∧
      (∃ K : ℝ, 0 < K ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          (P : Measure ((Fin (d 0) → ℝ) × (Fin (d (Fin.last 3)) → ℝ)))
          [IsProbabilityMeasure P] {N : ℕ}, 0 < N →
          ∀ {Z : Fin N → Ω → (Fin (d 0) → ℝ) × (Fin (d (Fin.last 3)) → ℝ)},
            (∀ i, Measurable (Z i)) → (∀ i, ProbabilityTheory.HasLaw (Z i) P μ) →
            ProbabilityTheory.iIndepFun Z μ →
            ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 →
            regressionSampleConst * (K * (Real.log (K / ε)) ^ 2 + Real.log (1 / δ)) / ε ^ 2 ≤
              (N : ℝ) →
            1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ : Fin (mlpParamDim 2 d) → ℝ, r =
              |∫ q, clippedSquaredLoss (mlpEval 2 d σ q.1 θ) q.2 ∂P -
                (1 / (N : ℝ)) * ∑ i : Fin N,
                  clippedSquaredLoss (mlpEval 2 d σ (Z i ω).1 θ) (Z i ω).2|} ≤ ε}) := by
  intro d σ idx0 xNeg xPos
  have hdim : mlpParamDim 2 d = 20 := by decide
  have hσ : ∀ l : Fin 2, IsModernScalarActivation (σ l) := fun l ↦ by
    fin_cases l; exacts [isModernScalarActivation_elu 0, isModernScalarActivation_sigmoid]
  let θ₀ : Fin (mlpParamDim 2 d) → ℝ :=
    packMLPParams 2 d (fun _ ↦ Matrix.of fun _ _ ↦ 1) (fun _ _ ↦ 0)
  have hsum2 : ∀ {m : ℕ} (hm : m = 2) (f : Fin m → ℝ),
      ∑ j : Fin m, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := fun hm f ↦ by
    subst hm; exact Fin.sum_univ_two f
  have hsum3 : ∀ {m : ℕ} (hm : m = 3) (f : Fin m → ℝ),
      ∑ j : Fin m, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := fun hm f ↦ by
    subst hm; exact Fin.sum_univ_three f
  have haff0 : ∀ (x : Fin (d 0) → ℝ) (i : Fin (d (0 : Fin 2).succ.castSucc)),
      affineLayerParamEval (mlpHiddenState 2 d σ x θ₀ (0 : Fin 2).castSucc)
        (mlpLayerParam 2 d θ₀ (0 : Fin 2).castSucc) i = x ⟨0, by decide⟩ + x ⟨1, by decide⟩ :=
    fun x i ↦ by
      simp only [θ₀, mlpLayerParam_packMLPParams, affineLayerParamEval_append, Pi.add_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Fin.castSucc_zero,
        mlpHiddenState_zero]
      rw [hsum2 (by decide : d 0 = 2), add_zero]
  have hL0 : ∀ i : Fin (d (0 : Fin 2).succ.castSucc),
      mlpHiddenState 2 d σ xNeg θ₀ (0 : Fin 2).succ i = 0 := fun i ↦ by
    rw [mlpHiddenState_succ, coordwiseActivation_apply, haff0,
      show σ 0 = eluActivation 0 from rfl, eluActivation_def]
    simp [xNeg]
  have hL1 : ∀ i : Fin (d (0 : Fin 2).succ.castSucc),
      mlpHiddenState 2 d σ xPos θ₀ (0 : Fin 2).succ i = 2 := fun i ↦ by
    rw [mlpHiddenState_succ, coordwiseActivation_apply, haff0,
      show σ 0 = eluActivation 0 from rfl, eluActivation_def]
    simp [xPos]; norm_num
  have haff1 : ∀ (x : Fin (d 0) → ℝ) (j : Fin (d (1 : Fin 2).succ.castSucc)),
      affineLayerParamEval (mlpHiddenState 2 d σ x θ₀ (1 : Fin 2).castSucc)
        (mlpLayerParam 2 d θ₀ (1 : Fin 2).castSucc) j =
        mlpHiddenState 2 d σ x θ₀ (0 : Fin 2).succ ⟨0, by decide⟩ +
        mlpHiddenState 2 d σ x θ₀ (0 : Fin 2).succ ⟨1, by decide⟩ +
        mlpHiddenState 2 d σ x θ₀ (0 : Fin 2).succ ⟨2, by decide⟩ := fun x j ↦ by
    simp only [θ₀, mlpLayerParam_packMLPParams, affineLayerParamEval_append, Pi.add_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]
    rw [hsum3 (by decide : d (1 : Fin 2).castSucc.castSucc = 3)]
    rw [add_zero]
    rfl
  have hneg : mlpEval 2 d σ xNeg θ₀ idx0 = 1 := by
    rw [show θ₀ = packMLPParams 2 d _ _ from rfl, mlpEval_packMLPParams]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.of_apply, one_mul]
    rw [hsum2 (by decide : d (Fin.last 2 : Fin 3).castSucc = 2)]
    have h2 : ∀ j : Fin (d (1 : Fin 2).succ.castSucc),
        mlpHiddenState 2 d σ xNeg θ₀ (1 : Fin 2).succ j = sigmoidActivation 0 := fun j ↦ by
      rw [mlpHiddenState_succ, coordwiseActivation_apply, haff1, hL0, hL0, hL0]
      norm_num [show σ 1 = sigmoidActivation from rfl]
    have h2a := h2 ⟨0, by decide⟩; have h2b := h2 ⟨1, by decide⟩
    change mlpHiddenState 2 d σ xNeg θ₀ (1 : Fin 2).succ ⟨0, by decide⟩ +
      mlpHiddenState 2 d σ xNeg θ₀ (1 : Fin 2).succ ⟨1, by decide⟩ + 0 = 1
    rw [h2a, h2b]; norm_num [sigmoidActivation_def]
  have hpos : 1 < mlpEval 2 d σ xPos θ₀ idx0 := by
    rw [show θ₀ = packMLPParams 2 d _ _ from rfl, mlpEval_packMLPParams]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.of_apply, one_mul]
    rw [hsum2 (by decide : d (Fin.last 2 : Fin 3).castSucc = 2)]
    have h2 : ∀ j : Fin (d (1 : Fin 2).succ.castSucc),
        mlpHiddenState 2 d σ xPos θ₀ (1 : Fin 2).succ j = sigmoidActivation 6 := fun j ↦ by
      rw [mlpHiddenState_succ, coordwiseActivation_apply, haff1, hL1, hL1, hL1]
      norm_num [show σ 1 = sigmoidActivation from rfl]
    have hsig6 : (1 / 2 : ℝ) < sigmoidActivation 6 := by
      rw [sigmoidActivation_def, lt_div_iff₀ (add_pos one_pos (Real.exp_pos (-6)))]
      have hexp : Real.exp (-6 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have h2a := h2 ⟨0, by decide⟩; have h2b := h2 ⟨1, by decide⟩
    change 1 < mlpHiddenState 2 d σ xPos θ₀ (1 : Fin 2).succ ⟨0, by decide⟩ +
      mlpHiddenState 2 d σ xPos θ₀ (1 : Fin 2).succ ⟨1, by decide⟩ + 0
    rw [h2a, h2b]; linarith
  exact ⟨hdim, ⟨θ₀, ne_of_lt (hneg.symm ▸ hpos)⟩, hσ, mlp_definable_anExp 2 d σ hσ,
    mlp_sample_complexity_regression 2 d σ hσ
      (clippedSquaredLoss_definable Real.anExpOMinimalStructure _) clippedSquaredLoss_mem_Icc⟩

/-- Joint non-degenerate domain witness for fixed Transformers: a 1-layer 2-head post-LN
transformer (`N = 3`, `L = 1`, `T = 2`, `d = ![2, 2]`, `H = ![2]`, `d_k = ![2]`, `d_v = ![2]`,
`d_ff = ![3]`, `d_out = 1`, `geluTanhActivation`, `layerNorm`, `boundedFourierPE` on
`discretePosDom 2`) with `62` trainable parameters, nontrivial `tokenSeqDom 3 2` membership, joint
`ℝ_{an,exp}`-definability, and regression sample complexity with `clippedSquaredLoss`. -/
theorem transformer_nontrivial_witness :
    let pe : Fin 2 → Fin 2 → ℝ :=
      fun t ↦ boundedFourierPE (r := 1) (M := 1) (fun _ _ ↦ (1 / 4 : ℝ)) 0 ![((t.1 + 1 : ℕ) : ℝ)]
    let arch : TransformerArchitecture :=
      { vocabSize := 3, depth := 1, seqLen := 2, outDim := 1
        vocabSize_pos := by decide, depth_pos := by decide, seqLen_pos := by decide
        outDim_pos := by decide
        width := ![2, 2], width_pos := fun l ↦ by fin_cases l <;> decide
        numHeads := ![2], numHeads_pos := fun l ↦ by fin_cases l; decide
        keyDim := ![2], keyDim_pos := fun l ↦ by fin_cases l; decide
        valDim := ![2], valDim_pos := fun l ↦ by fin_cases l; decide
        ffDim := ![3], ffDim_pos := fun l ↦ by fin_cases l; decide
        attnScale := 1, attnScale_pos := one_pos
        normEps := 1, normEps_pos := one_pos
        posEnc := pe
        blocks₁ := fun _ _ ↦ Finset.univ
        blocks₁_part := fun l ↦ isCoordPartition_layerNorm (![2, 2] l.succ)
        gamma₁ := fun _ _ ↦ 1, beta₁ := fun _ _ ↦ 0
        blocks₂ := fun _ _ ↦ Finset.univ
        blocks₂_part := fun l ↦ isCoordPartition_layerNorm (![2, 2] l.succ)
        gamma₂ := fun _ _ ↦ 1, beta₂ := fun _ _ ↦ 0
        act := fun _ ↦ geluTanhActivation }
    arch.paramDim = 62 ∧
      (![(1 : ℝ), 2] ∈ tokenSeqDom 3 2) ∧
      (∀ t : Fin 2, ![(t.1 + 1 : ℝ)] ∈ discretePosDom 2) ∧
      (∀ l : Fin 1, IsModernScalarActivation (arch.act l)) ∧
      Real.anExpOMinimalStructure.IsDefinableMap Set.univ
        (fun z : Fin (arch.seqLen + arch.paramDim) → ℝ ↦
          transformerEval arch (OMinimalStructure.splitLeft z)
            (OMinimalStructure.splitRight z)) ∧
      (∃ K : ℝ, 0 < K ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          (P : Measure ((Fin arch.seqLen → ℝ) × (Fin (arch.seqLen * arch.outDim) → ℝ)))
          [IsProbabilityMeasure P] {N : ℕ}, 0 < N →
          ∀ {Z : Fin N → Ω → (Fin arch.seqLen → ℝ) × (Fin (arch.seqLen * arch.outDim) → ℝ)},
            (∀ i, Measurable (Z i)) → (∀ i, ProbabilityTheory.HasLaw (Z i) P μ) →
            ProbabilityTheory.iIndepFun Z μ →
            ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 →
            regressionSampleConst * (K * (Real.log (K / ε)) ^ 2 + Real.log (1 / δ)) / ε ^ 2 ≤
              (N : ℝ) →
            1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ : Fin arch.paramDim → ℝ, r =
              |∫ q, clippedSquaredLoss (transformerEval arch q.1 θ) q.2 ∂P -
                (1 / (N : ℝ)) * ∑ i : Fin N,
                  clippedSquaredLoss (transformerEval arch (Z i ω).1 θ) (Z i ω).2|} ≤ ε}) := by
  intro pe arch
  have hdim : arch.paramDim = 62 := by
    simp only [arch, TransformerArchitecture.paramDim_def, transformerParamDim_def,
      transformerBlockParamDim_def]
    decide
  have htok : ![(1 : ℝ), 2] ∈ tokenSeqDom 3 2 := fun t ↦ by
    fin_cases t
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  have hpos : ∀ t : Fin 2, ![(t.1 + 1 : ℝ)] ∈ discretePosDom 2 := fun t ↦ by
    rw [discretePosDom_def]; exact ⟨t, rfl⟩
  have hact : ∀ l : Fin 1, IsModernScalarActivation (arch.act l) := fun _ ↦
    isModernScalarActivation_geluTanh
  exact ⟨hdim, htok, hpos, hact, transformer_definable_anExp arch hact,
    transformer_sample_complexity_regression arch hact
      (clippedSquaredLoss_definable Real.anExpOMinimalStructure _) clippedSquaredLoss_mem_Icc⟩

end Papers.arxiv_2605_07097
