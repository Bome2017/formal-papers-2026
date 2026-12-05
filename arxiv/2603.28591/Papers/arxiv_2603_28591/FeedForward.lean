module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Sara-Viola Kuntz, Tobias
   Wöhrer, "Universal Approximation Constraints of Narrow ResNets: The Tunnel Effect",
   arXiv:2603.28591 (v1), https://arxiv.org/abs/2603.28591v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28591.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Feed-Forward Neural Networks, MLPs, and Zero-Skip ResNets

Formalization of feed-forward neural networks (FNNs), multilayer perceptrons (MLPs), their
normal-form weight rank reduction, and their equivalence to ResNets with zero skip parameter
(`ε = 0`) (Section 4.1 and Appendix A.2 of `arXiv:2603.28591v1`).

## Main declarations

- `inDim`, `outDim`, `FNNArch`, `FNNArch.stateAt`, `FNNArch.eval`, `FNNArch.IsRegular`,
  `FNNArch.IsWellFormed`, `FNNArch.contDiff_eval`, `FNNArch.IsNonAugmented`, `fnnClass`,
  `nonAugmentedFnnClass`: general feed-forward architectures with variable layer widths.
- `MLPArch`, `MLPArch.toFNNArch`, `MLPArch.toANNChain`, `MLPArch.eval_eq_annChain_realize`,
  `MLPArch.IsRegular`, `MLPArch.IsWellFormed`, `MLPArch.IsNonAugmented`, `mlpClass`,
  `nonAugmentedMlpClass`: canonical MLP architectures and `NeuralNetwork.ANNChain` bridge.
- `matrix_rank_factorization`, `mlp_normal_form`: matrix rank factorization and normal-form
  reduction of an MLP to full-rank weight matrices.
- `prop_resnet_mlp_a`, `prop_resnet_mlp_b`, `canonical_prop_resnet_mlp_a`,
  `canonical_prop_resnet_mlp_b`: exact equivalence between zero-skip ResNets and FNNs / MLPs.

## Source correspondence

- `\label{def:feedforward}` & `\label{def:mlp_classes}`: `FNNArch`, `MLPArch`, `fnnClass`,
  `nonAugmentedFnnClass`, `mlpClass`, `nonAugmentedMlpClass`.
- `\label{eq:activatedstates}`: `MLPArch.toANNChain`, `MLPArch.eval_eq_annChain_realize`.
- `\label{th:mlp_normalform}`: `matrix_rank_factorization`, `mlp_normal_form`.
- `\label{prop:resnet_mlp}` (and Appendix A.2 `\label{app:proof_resnet_mlp}`):
  `prop_resnet_mlp_a`, `prop_resnet_mlp_b`, `canonical_prop_resnet_mlp_a`,
  `canonical_prop_resnet_mlp_b`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2603_28591

/-! ### Layer Dimension Indexing and Cast Helpers -/

/-- Input dimension `n_{l-1}` of FNN/MLP layer `l : Fin (L + 2)`, with `n_{-1} = n_in`. -/
def inDim (n_in : ℕ) {L : ℕ} (hiddenWidth : Fin (L + 1) → ℕ) (l : Fin (L + 2)) : ℕ :=
  Fin.cons (α := fun _ ↦ ℕ) n_in hiddenWidth l

/-- Output dimension `n_l` of FNN/MLP layer `l : Fin (L + 2)`, with `n_{L+1} = n_out`. -/
def outDim (n_out : ℕ) {L : ℕ} (hiddenWidth : Fin (L + 1) → ℕ) (l : Fin (L + 2)) : ℕ :=
  Fin.snoc (α := fun _ ↦ ℕ) hiddenWidth n_out l

@[simp, grind =]
lemma inDim_zero (n_in : ℕ) {L : ℕ} (hiddenWidth : Fin (L + 1) → ℕ) :
    inDim n_in hiddenWidth 0 = n_in := Fin.cons_zero _ _

@[simp, grind =]
lemma inDim_succ (n_in : ℕ) {L : ℕ} (hiddenWidth : Fin (L + 1) → ℕ) (l : Fin (L + 1)) :
    inDim n_in hiddenWidth l.succ = hiddenWidth l := Fin.cons_succ _ _ _

@[simp, grind =]
lemma outDim_castSucc (n_out : ℕ) {L : ℕ} (hiddenWidth : Fin (L + 1) → ℕ) (l : Fin (L + 1)) :
    outDim n_out hiddenWidth l.castSucc = hiddenWidth l := Fin.snoc_castSucc _ _ _

@[simp, grind =]
lemma outDim_last (n_out : ℕ) {L : ℕ} (hiddenWidth : Fin (L + 1) → ℕ) :
    outDim n_out hiddenWidth (Fin.last (L + 1)) = n_out := Fin.snoc_last _ _

lemma inDim_succ_eq_outDim_castSucc (n_in n_out : ℕ) {L : ℕ}
    (hiddenWidth : Fin (L + 1) → ℕ) (l : Fin (L + 1)) :
    inDim n_in hiddenWidth l.succ = outDim n_out hiddenWidth l.castSucc := by
  simp

private lemma contDiff_castVec {m n : ℕ} {k : WithTop ℕ∞} (h : m = n) :
    ContDiff ℝ k (NeuralNetwork.castVec h) :=
  contDiff_pi.2 fun i ↦ contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) (i.cast h)

private lemma norm_castVec {m n : ℕ} (h : m = n) (x : Fin n → ℝ) :
    ‖NeuralNetwork.castVec h x‖ = ‖x‖ := by
  subst h; rfl

private lemma castVec_symm_castVec {m n : ℕ} (h : m = n) (x : Fin m → ℝ) :
    NeuralNetwork.castVec h (NeuralNetwork.castVec h.symm x) = x := by
  subst h; rfl

private def castMat {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (A : Matrix (Fin a) (Fin b) ℝ) : Matrix (Fin a') (Fin b') ℝ :=
  fun i j ↦ A (i.cast ha.symm) (j.cast hb.symm)

private lemma isFullRank_castMat {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (A : Matrix (Fin a) (Fin b) ℝ) : IsFullRank (castMat ha hb A) ↔ IsFullRank A := by
  subst ha hb; rfl

private lemma castMat_mulVec {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (A : Matrix (Fin a) (Fin b) ℝ) (v : Fin b' → ℝ) :
    castMat ha hb A *ᵥ v = NeuralNetwork.castVec ha.symm (A *ᵥ NeuralNetwork.castVec hb v) := by
  subst ha hb; rfl

private lemma castMat_mul {a b c a' b' c' : ℕ} (ha : a = a') (hb : b = b') (hc : c = c')
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    castMat ha hc (A * B) = castMat ha hb A * castMat hb hc B := by
  subst ha hb hc; rfl

private lemma fin_val_eq_last_succ (L : ℕ) : (Fin.last (L + 1) : Fin (L + 2)) = (Fin.last L).succ :=
  rfl

private lemma fin_castSucc_zero (L : ℕ) : (0 : Fin (L + 2)) = (0 : Fin (L + 1)).castSucc :=
  rfl

private lemma castVec_outDim_eq {n_out L : ℕ} {hid : Fin (L + 1) → ℕ}
    {a b : Fin (L + 2)} (hab : a = b) {m : ℕ}
    (ha : m = outDim n_out hid a) (hb : m = outDim n_out hid b)
    (f : ∀ l : Fin (L + 2), Fin (outDim n_out hid l) → ℝ) :
    NeuralNetwork.castVec ha (f a) = NeuralNetwork.castVec hb (f b) := by
  subst hab; rfl

private lemma castMat_rfl {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    castMat rfl rfl A = A := rfl

private lemma canonicalLayer_cast_eval {a m c a' m' c' : ℕ}
    (ha : a' = a) (hm : m' = m) (hc : c' = c)
    (s : ℝ) (σ : ℝ → ℝ) (θ : CanonicalLayer a m c) (x : Fin a' → ℝ) :
    CanonicalLayer.eval σ
      { W := castMat hm.symm ha.symm θ.W
        Wtilde := castMat hc.symm hm.symm (s • θ.Wtilde)
        b := NeuralNetwork.castVec hm θ.b
        btilde := NeuralNetwork.castVec hc (s • θ.btilde) } x =
      NeuralNetwork.castVec hc (s • θ.eval σ (NeuralNetwork.castVec ha.symm x)) := by
  subst ha hm hc
  ext i
  simp only [CanonicalLayer.eval_apply, CanonicalLayer.preAct_def, castMat_rfl,
    NeuralNetwork.castVec_rfl, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_add]

private lemma canonicalLayer_cast_eval_unscaled {a m c a' m' c' : ℕ}
    (ha : a' = a) (hm : m' = m) (hc : c' = c)
    (σ : ℝ → ℝ) (θ : CanonicalLayer a m c) (x : Fin a' → ℝ) :
    CanonicalLayer.eval σ
      { W := castMat hm.symm ha.symm θ.W
        Wtilde := castMat hc.symm hm.symm θ.Wtilde
        b := NeuralNetwork.castVec hm θ.b
        btilde := NeuralNetwork.castVec hc θ.btilde } x =
      NeuralNetwork.castVec hc (θ.eval σ (NeuralNetwork.castVec ha.symm x)) := by
  subst ha hm hc; rfl

/-! ### Feed-Forward Neural Networks and Multilayer Perceptrons -/

/-- General feed-forward neural network architecture with `L + 2` layers `h_0, ..., h_{L+1}` and
variable layer widths `hiddenWidth : Fin (L + 1) → ℕ`. -/
structure FNNArch (n_in n_out L : ℕ) where
  /-- Global scaling parameter `δ`. -/
  stepParam : ℝ
  /-- Hidden-layer widths `n_0, ..., n_L`. -/
  hiddenWidth : Fin (L + 1) → ℕ
  /-- Parameter dimension `p_l` of layer `l`. -/
  paramDim : Fin (L + 2) → ℕ
  /-- Layer maps `f_l : ℝ^{n_{l-1}} × ℝ^{p_l} → ℝ^{n_l}`. -/
  layerFunc : (l : Fin (L + 2)) →
    (Fin (inDim n_in hiddenWidth l) → ℝ) →
    (Fin (paramDim l) → ℝ) →
    (Fin (outDim n_out hiddenWidth l) → ℝ)
  /-- Chosen layer parameter vectors `θ_l ∈ ℝ^{p_l}`. -/
  params : (l : Fin (L + 2)) → (Fin (paramDim l) → ℝ)

namespace FNNArch

/-- Iterative layer state `h_l(x) = δ f_l(h_{l-1}(x), θ_l)` for `l : Fin (L + 2)` with
`h_{-1}(x) = x`. -/
def stateAt {n_in n_out L : ℕ} (fnn : FNNArch n_in n_out L) :
    ∀ l : Fin (L + 2), (Fin n_in → ℝ) → (Fin (outDim n_out fnn.hiddenWidth l) → ℝ) :=
  Fin.induction
    (fun x ↦ fnn.stepParam •
      fnn.layerFunc 0 (NeuralNetwork.castVec (inDim_zero n_in fnn.hiddenWidth) x) (fnn.params 0))
    (fun l prev x ↦ fnn.stepParam •
      fnn.layerFunc l.succ
        (NeuralNetwork.castVec (inDim_succ_eq_outDim_castSucc n_in n_out fnn.hiddenWidth l)
          (prev x))
        (fnn.params l.succ))

@[simp, grind =]
lemma stateAt_zero {n_in n_out L : ℕ} (fnn : FNNArch n_in n_out L) (x : Fin n_in → ℝ) :
    fnn.stateAt 0 x = fnn.stepParam •
      fnn.layerFunc 0 (NeuralNetwork.castVec (inDim_zero n_in fnn.hiddenWidth) x)
        (fnn.params 0) := rfl

@[simp, grind =]
lemma stateAt_succ {n_in n_out L : ℕ} (fnn : FNNArch n_in n_out L) (l : Fin (L + 1))
    (x : Fin n_in → ℝ) :
    fnn.stateAt l.succ x = fnn.stepParam •
      fnn.layerFunc l.succ
        (NeuralNetwork.castVec (inDim_succ_eq_outDim_castSucc n_in n_out fnn.hiddenWidth l)
          (fnn.stateAt l.castSucc x))
        (fnn.params l.succ) := by
  simp [stateAt]

/-- Input-output map `Φ̄(x) = h_{L+1}(x)` realized by an FNN architecture. -/
def eval {n_in n_out L : ℕ} (fnn : FNNArch n_in n_out L) (x : Fin n_in → ℝ) : Fin n_out → ℝ :=
  NeuralNetwork.castVec (outDim_last n_out fnn.hiddenWidth).symm
    (fnn.stateAt (Fin.last (L + 1)) x)

lemma eval_def {n_in n_out L : ℕ} (fnn : FNNArch n_in n_out L) (x : Fin n_in → ℝ) :
    fnn.eval x = NeuralNetwork.castVec (outDim_last n_out fnn.hiddenWidth).symm
      (fnn.stateAt (Fin.last (L + 1)) x) := rfl

/-- `C^k` regularity of an FNN: each layer map `f_l(·, θ_l)` is `C^k`. -/
def IsRegular {n_in n_out L : ℕ} (k : ℕ) (fnn : FNNArch n_in n_out L) : Prop :=
  ∀ l : Fin (L + 2), ContDiff ℝ k (fun h ↦ fnn.layerFunc l h (fnn.params l))

lemma isRegular_def {n_in n_out L : ℕ} (k : ℕ) (fnn : FNNArch n_in n_out L) :
    fnn.IsRegular k ↔ ∀ l : Fin (L + 2), ContDiff ℝ k (fun h ↦ fnn.layerFunc l h (fnn.params l)) :=
  Iff.rfl

/-- Well-formedness of a `C^k` FNN (`δ > 0` and `IsRegular k`). -/
def IsWellFormed {n_in n_out L : ℕ} (k : ℕ) (fnn : FNNArch n_in n_out L) : Prop :=
  0 < fnn.stepParam ∧ fnn.IsRegular k

lemma isWellFormed_def {n_in n_out L : ℕ} (k : ℕ) (fnn : FNNArch n_in n_out L) :
    fnn.IsWellFormed k ↔ 0 < fnn.stepParam ∧ fnn.IsRegular k := Iff.rfl

lemma IsWellFormed.isRegular {n_in n_out L k : ℕ} {fnn : FNNArch n_in n_out L}
    (h : fnn.IsWellFormed k) : fnn.IsRegular k := h.2

/-- Every intermediate state map `fnn.stateAt l` is `C^k` for a `C^k`-regular FNN. -/
theorem contDiff_stateAt {n_in n_out L k : ℕ} {fnn : FNNArch n_in n_out L}
    (hreg : fnn.IsRegular k) (l : Fin (L + 2)) : ContDiff ℝ k (fnn.stateAt l) := by
  induction l using Fin.induction with
  | zero =>
    have h0 : fnn.stateAt 0 = fun x ↦ fnn.stepParam •
        fnn.layerFunc 0 (NeuralNetwork.castVec (inDim_zero n_in fnn.hiddenWidth) x)
          (fnn.params 0) := rfl
    rw [h0]
    exact ContDiff.const_smul fnn.stepParam (ContDiff.comp (hreg 0) (contDiff_castVec _))
  | succ j ih =>
    have hs : fnn.stateAt j.succ = fun x ↦ fnn.stepParam •
        fnn.layerFunc j.succ
          (NeuralNetwork.castVec (inDim_succ_eq_outDim_castSucc n_in n_out fnn.hiddenWidth j)
            (fnn.stateAt j.castSucc x))
          (fnn.params j.succ) := funext fun x ↦ fnn.stateAt_succ j x
    rw [hs]
    exact ContDiff.const_smul fnn.stepParam
      (ContDiff.comp (hreg j.succ) (ContDiff.comp (contDiff_castVec _) ih))

/-- The input-output map `fnn.eval` of a `C^k`-regular FNN is `C^k` on `ℝ^{n_in}`. -/
theorem contDiff_eval {n_in n_out L k : ℕ} {fnn : FNNArch n_in n_out L}
    (hreg : fnn.IsRegular k) : ContDiff ℝ k fnn.eval :=
  ContDiff.comp (contDiff_castVec _) (fnn.contDiff_stateAt hreg (Fin.last (L + 1)))

/-- Non-augmented classification (`n_l ≤ n_{l-1}` for all `l`) for an FNN architecture. -/
def IsNonAugmented {n_in n_out L : ℕ} (fnn : FNNArch n_in n_out L) : Prop :=
  ∀ l : Fin (L + 2), outDim n_out fnn.hiddenWidth l ≤ inDim n_in fnn.hiddenWidth l

@[simp, grind =]
lemma isNonAugmented_iff {n_in n_out L : ℕ} {fnn : FNNArch n_in n_out L} :
    fnn.IsNonAugmented ↔
      ∀ l : Fin (L + 2), outDim n_out fnn.hiddenWidth l ≤ inDim n_in fnn.hiddenWidth l :=
  Iff.rfl

end FNNArch

/-- Class `FNN^k_δ(ℝ^{n_in}, ℝ^{n_out})` of input-output maps realized by `C^k` FNNs. -/
def fnnClass (k : ℕ) (δ : ℝ) (n_in n_out : ℕ) : Set ((Fin n_in → ℝ) → (Fin n_out → ℝ)) :=
  {Φ | ∃ (L : ℕ) (fnn : FNNArch n_in n_out L),
    fnn.stepParam = δ ∧ fnn.IsRegular k ∧ Φ = fnn.eval}

@[simp, grind =] lemma mem_fnnClass_iff {k : ℕ} {δ : ℝ} {n_in n_out : ℕ}
    {Φ : (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    Φ ∈ fnnClass k δ n_in n_out ↔
      ∃ (L : ℕ) (fnn : FNNArch n_in n_out L),
        fnn.stepParam = δ ∧ fnn.IsRegular k ∧ Φ = fnn.eval := Iff.rfl

/-- Class `FNN^k_{δ,N}(ℝ^{n_in}, ℝ^{n_out})` of non-augmented `C^k` FNNs. -/
def nonAugmentedFnnClass (k : ℕ) (δ : ℝ) (n_in n_out : ℕ) :
    Set ((Fin n_in → ℝ) → (Fin n_out → ℝ)) :=
  {Φ | ∃ (L : ℕ) (fnn : FNNArch n_in n_out L),
    fnn.IsNonAugmented ∧ fnn.stepParam = δ ∧ fnn.IsRegular k ∧ Φ = fnn.eval}

@[simp, grind =] lemma mem_nonAugmentedFnnClass_iff {k : ℕ} {δ : ℝ} {n_in n_out : ℕ}
    {Φ : (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    Φ ∈ nonAugmentedFnnClass k δ n_in n_out ↔
      ∃ (L : ℕ) (fnn : FNNArch n_in n_out L),
        fnn.IsNonAugmented ∧ fnn.stepParam = δ ∧ fnn.IsRegular k ∧ Φ = fnn.eval := Iff.rfl

theorem nonAugmentedFnnClass_subset_fnnClass (k : ℕ) (δ : ℝ) (n_in n_out : ℕ) :
    nonAugmentedFnnClass k δ n_in n_out ⊆ fnnClass k δ n_in n_out := by
  rintro Φ ⟨L, fnn, -, hδ, hreg, rfl⟩
  exact ⟨L, fnn, hδ, hreg, rfl⟩

/-- Multilayer perceptron (MLP) architecture with canonical two-affine layers `CanonicalLayer`. -/
structure MLPArch (n_in n_out L : ℕ) where
  /-- Global scaling parameter `δ`. -/
  stepParam : ℝ
  /-- Hidden-layer widths `n_0, ..., n_L`. -/
  hiddenWidth : Fin (L + 1) → ℕ
  /-- Intermediate pre-activation dimensions `m_0, ..., m_{L+1}`. -/
  interDim : Fin (L + 2) → ℕ
  /-- Scalar activation functions `σ_l : ℝ → ℝ` at layer `l`. -/
  act : Fin (L + 2) → ℝ → ℝ
  /-- Canonical layer parameters `(W_l, W̃_l, b_l, b̃_l)`. -/
  layerParams : (l : Fin (L + 2)) →
    CanonicalLayer (inDim n_in hiddenWidth l) (interDim l) (outDim n_out hiddenWidth l)

namespace MLPArch

/-- Embeds an `MLPArch` into a general `FNNArch` via parameter flattening. -/
def toFNNArch {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) : FNNArch n_in n_out L where
  stepParam := mlp.stepParam
  hiddenWidth := mlp.hiddenWidth
  paramDim l :=
    mlp.interDim l * inDim n_in mlp.hiddenWidth l +
      outDim n_out mlp.hiddenWidth l * mlp.interDim l +
      mlp.interDim l + outDim n_out mlp.hiddenWidth l
  layerFunc l h v := (CanonicalLayer.unflatten v).eval (mlp.act l) h
  params l := (mlp.layerParams l).flatten

@[simp, grind =]
lemma toFNNArch_stepParam {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) :
    mlp.toFNNArch.stepParam = mlp.stepParam := rfl

@[simp, grind =]
lemma toFNNArch_hiddenWidth {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) :
    mlp.toFNNArch.hiddenWidth = mlp.hiddenWidth := rfl

@[simp, grind =]
lemma toFNNArch_layerFunc_params {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L)
    (l : Fin (L + 2)) (h : Fin (inDim n_in mlp.hiddenWidth l) → ℝ) :
    mlp.toFNNArch.layerFunc l h (mlp.toFNNArch.params l) =
      (mlp.layerParams l).eval (mlp.act l) h := by
  simp [toFNNArch]

/-- Input-output map realized by an MLP architecture. -/
def eval {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) (x : Fin n_in → ℝ) : Fin n_out → ℝ :=
  mlp.toFNNArch.eval x

lemma eval_def {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) (x : Fin n_in → ℝ) :
    mlp.eval x = mlp.toFNNArch.eval x := rfl

@[simp, grind =]
lemma eval_eq_toFNNArch_eval {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) :
    mlp.eval = mlp.toFNNArch.eval := rfl

/-- Pre-activated state `a_l(x) = W_l h_{l-1}(x) + b_l ∈ ℝ^{m_l}` at layer `l : Fin (L + 2)`. -/
def preActAt {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) :
    ∀ l : Fin (L + 2), (Fin n_in → ℝ) → (Fin (mlp.interDim l) → ℝ) :=
  Fin.cases
    (fun x ↦ (mlp.layerParams 0).preAct (NeuralNetwork.castVec (inDim_zero n_in mlp.hiddenWidth) x))
    (fun l x ↦ (mlp.layerParams l.succ).preAct
      (NeuralNetwork.castVec (inDim_succ_eq_outDim_castSucc n_in n_out mlp.hiddenWidth l)
        (mlp.toFNNArch.stateAt l.castSucc x)))

@[simp, grind =]
lemma preActAt_zero {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) (x : Fin n_in → ℝ) :
    mlp.preActAt 0 x =
      (mlp.layerParams 0).preAct (NeuralNetwork.castVec (inDim_zero n_in mlp.hiddenWidth) x) :=
  rfl

@[simp, grind =]
lemma preActAt_succ {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) (l : Fin (L + 1))
    (x : Fin n_in → ℝ) :
    mlp.preActAt l.succ x = (mlp.layerParams l.succ).preAct
      (NeuralNetwork.castVec (inDim_succ_eq_outDim_castSucc n_in n_out mlp.hiddenWidth l)
        (mlp.toFNNArch.stateAt l.castSucc x)) := rfl

/-- Scaled outer affine transformation `z ↦ δ • (W̃_l z + b̃_l)` of MLP layer `l`. -/
def scaledOuterAffine {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) (l : Fin (L + 2)) :
    NeuralNetwork.AffineLayer (mlp.interDim l) (outDim n_out mlp.hiddenWidth l) where
  weight := mlp.stepParam • (mlp.layerParams l).Wtilde
  bias := mlp.stepParam • (mlp.layerParams l).btilde

lemma scaledOuterAffine_def {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) (l : Fin (L + 2)) :
    mlp.scaledOuterAffine l =
      { weight := mlp.stepParam • (mlp.layerParams l).Wtilde
        bias := mlp.stepParam • (mlp.layerParams l).btilde } := rfl

lemma stateAt_eq_scaledOuterAffine {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L)
    (l : Fin (L + 2)) (x : Fin n_in → ℝ) :
    mlp.toFNNArch.stateAt l x =
      (mlp.scaledOuterAffine l).eval
        (NeuralNetwork.multidimAct (mlp.act l) (mlp.preActAt l x)) := by
  cases l using Fin.cases with
  | zero =>
    simp only [FNNArch.stateAt_zero, toFNNArch, CanonicalLayer.unflatten_flatten,
      preActAt_zero, scaledOuterAffine]
    ext i
    simp only [CanonicalLayer.eval_apply, NeuralNetwork.AffineLayer.eval_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, mul_add]
  | succ k =>
    simp only [FNNArch.stateAt_succ, toFNNArch, CanonicalLayer.unflatten_flatten,
      preActAt_succ, scaledOuterAffine]
    ext i
    simp only [CanonicalLayer.eval_apply, NeuralNetwork.AffineLayer.eval_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, mul_add]

/-- Recursive suffix builder for `MLPArch.toANNChain`. -/
def toANNChainTail {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) :
    ∀ (r j : ℕ), (hjr : j + r = L + 1) → NeuralNetwork.ANNChain (mlp.interDim ⟨j, by omega⟩) n_out
  | 0, j, hjr =>
    have hj_last : (⟨j, by omega⟩ : Fin (L + 2)) = Fin.last (L + 1) := Fin.ext (by simp; omega)
    NeuralNetwork.ANNChain.single
      ((mlp.scaledOuterAffine ⟨j, by omega⟩).cast rfl (by rw [hj_last, outDim_last]))
  | r' + 1, j, hjr =>
    let l : Fin (L + 1) := ⟨j, by omega⟩
    let innerSucc := (mlp.layerParams l.succ).toAffineLayerInner
    let outerCast := (mlp.scaledOuterAffine l.castSucc).cast rfl
      (inDim_succ_eq_outDim_castSucc n_in n_out mlp.hiddenWidth l).symm
    let headLayer : NeuralNetwork.AffineLayer (mlp.interDim ⟨j, by omega⟩)
        (mlp.interDim ⟨j + 1, by omega⟩) :=
      innerSucc.comp outerCast
    NeuralNetwork.ANNChain.cons headLayer (toANNChainTail mlp r' (j + 1) (by omega))

/-- Converts an `MLPArch` into a `NeuralNetwork.ANNChain` by composing consecutive outer and inner
affine layers (`σ_l(a_l) ↦ a_{l+1}`) via `NeuralNetwork.AffineLayer.comp`. -/
def toANNChain {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) :
    NeuralNetwork.ANNChain n_in n_out :=
  let head0 : NeuralNetwork.AffineLayer n_in (mlp.interDim ⟨0, by omega⟩) :=
    (mlp.layerParams 0).toAffineLayerInner.cast (inDim_zero n_in mlp.hiddenWidth)
      (congrArg mlp.interDim (Fin.ext rfl : (0 : Fin (L + 2)) = ⟨0, by omega⟩))
  NeuralNetwork.ANNChain.cons head0 (toANNChainTail mlp (L + 1) 0 (zero_add _))

private lemma scaledOuterAffine_eval_congr {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L)
    {l₁ l₂ : Fin (L + 2)} (hl : l₁ = l₂) (σ : ℝ → ℝ) (hσ₂ : mlp.act l₂ = σ)
    (x : Fin n_in → ℝ) (h₁ : outDim n_out mlp.hiddenWidth l₁ = n_out)
    (h₂ : outDim n_out mlp.hiddenWidth l₂ = n_out) :
    NeuralNetwork.castVec h₁.symm
        ((mlp.scaledOuterAffine l₁).eval (NeuralNetwork.multidimAct σ (mlp.preActAt l₁ x))) =
      NeuralNetwork.castVec h₂.symm
        ((mlp.scaledOuterAffine l₂).eval
          (NeuralNetwork.multidimAct (mlp.act l₂) (mlp.preActAt l₂ x))) := by
  subst hl; rw [hσ₂]

private lemma realize_toANNChainTail {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L)
    {σ : ℝ → ℝ} (hσ : ∀ l : Fin (L + 2), mlp.act l = σ) (x : Fin n_in → ℝ) :
    ∀ (r j : ℕ) (hjr : j + r = L + 1),
      (toANNChainTail mlp r j hjr).realize σ
          (NeuralNetwork.multidimAct σ (mlp.preActAt ⟨j, by omega⟩ x)) =
        mlp.eval x
  | 0, j, hjr => by
    have hj_last : (⟨j, by omega⟩ : Fin (L + 2)) = Fin.last (L + 1) := Fin.ext (by simp; omega)
    simp only [toANNChainTail, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_cast, NeuralNetwork.castVec_rfl, eval_def, FNNArch.eval_def]
    rw [mlp.stateAt_eq_scaledOuterAffine (Fin.last (L + 1)) x]
    exact scaledOuterAffine_eval_congr mlp hj_last σ (hσ (Fin.last (L + 1))) x
      (by rw [hj_last, outDim_last]) (outDim_last n_out mlp.hiddenWidth)
  | r' + 1, j, hjr => by
    let l : Fin (L + 1) := ⟨j, by omega⟩
    have hcomp_eval :
        ((mlp.layerParams l.succ).toAffineLayerInner.comp
          ((mlp.scaledOuterAffine l.castSucc).cast rfl
            (inDim_succ_eq_outDim_castSucc n_in n_out mlp.hiddenWidth l).symm)).eval
          (NeuralNetwork.multidimAct σ (mlp.preActAt ⟨j, by omega⟩ x)) =
        mlp.preActAt ⟨j + 1, by omega⟩ x := by
      rw [NeuralNetwork.AffineLayer.eval_comp, NeuralNetwork.AffineLayer.eval_cast,
        NeuralNetwork.castVec_rfl]
      change (mlp.layerParams l.succ).toAffineLayerInner.eval
          (NeuralNetwork.castVec (inDim_succ_eq_outDim_castSucc n_in n_out mlp.hiddenWidth l)
            ((mlp.scaledOuterAffine l.castSucc).eval
              (NeuralNetwork.multidimAct σ (mlp.preActAt l.castSucc x)))) =
        mlp.preActAt l.succ x
      rw [← hσ l.castSucc, ← mlp.stateAt_eq_scaledOuterAffine l.castSucc x, preActAt_succ]
      rfl
    change (NeuralNetwork.ANNChain.cons _ (toANNChainTail mlp r' (j + 1) (by omega))).realize σ _ =
      mlp.eval x
    rw [NeuralNetwork.ANNChain.realize_cons, hcomp_eval]
    exact realize_toANNChainTail mlp hσ x r' (j + 1) (by omega)

/-- When every MLP layer shares the same scalar activation `σ`, `mlp.eval` agrees pointwise with
the `NeuralNetwork.ANNChain` realization `mlp.toANNChain.realize σ`. -/
theorem eval_eq_annChain_realize {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L)
    {σ : ℝ → ℝ} (hσ : ∀ l : Fin (L + 2), mlp.act l = σ) (x : Fin n_in → ℝ) :
    mlp.eval x = mlp.toANNChain.realize σ x := by
  dsimp only [toANNChain]
  rw [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.AffineLayer.eval_cast]
  change mlp.eval x =
    (toANNChainTail mlp (L + 1) 0 (zero_add _)).realize σ
      (NeuralNetwork.multidimAct σ (mlp.preActAt ⟨0, by omega⟩ x))
  exact (realize_toANNChainTail mlp hσ x (L + 1) 0 (zero_add _)).symm

/-- `C^k` regularity of an MLP (`σ_l ∈ C^k(ℝ, ℝ)` for all `l`). -/
def IsRegular {n_in n_out L : ℕ} (k : ℕ) (mlp : MLPArch n_in n_out L) : Prop :=
  ∀ l : Fin (L + 2), ContDiff ℝ k (mlp.act l)

lemma isRegular_def {n_in n_out L : ℕ} (k : ℕ) (mlp : MLPArch n_in n_out L) :
    mlp.IsRegular k ↔ ∀ l : Fin (L + 2), ContDiff ℝ k (mlp.act l) := Iff.rfl

/-- Well-formedness of a `C^k` MLP (`δ > 0` and `IsRegular k`). -/
def IsWellFormed {n_in n_out L : ℕ} (k : ℕ) (mlp : MLPArch n_in n_out L) : Prop :=
  0 < mlp.stepParam ∧ mlp.IsRegular k

lemma isWellFormed_def {n_in n_out L : ℕ} (k : ℕ) (mlp : MLPArch n_in n_out L) :
    mlp.IsWellFormed k ↔ 0 < mlp.stepParam ∧ mlp.IsRegular k := Iff.rfl

theorem IsRegular.toFNNArch {n_in n_out L k : ℕ} {mlp : MLPArch n_in n_out L}
    (h : mlp.IsRegular k) : mlp.toFNNArch.IsRegular k := by
  intro l
  have heq : (fun z ↦ mlp.toFNNArch.layerFunc l z (mlp.toFNNArch.params l)) =
      (mlp.layerParams l).eval (mlp.act l) := by
    funext z; exact mlp.toFNNArch_layerFunc_params l z
  rw [heq]
  exact (mlp.layerParams l).contDiff_eval (h l)

theorem IsWellFormed.toFNNArch {n_in n_out L k : ℕ} {mlp : MLPArch n_in n_out L}
    (h : mlp.IsWellFormed k) : mlp.toFNNArch.IsWellFormed k :=
  ⟨h.1, h.2.toFNNArch⟩

/-- The input-output map `mlp.eval` of a `C^k`-regular MLP is `C^k` on `ℝ^{n_in}`. -/
theorem contDiff_eval {n_in n_out L k : ℕ} {mlp : MLPArch n_in n_out L}
    (h : mlp.IsRegular k) : ContDiff ℝ k mlp.eval :=
  mlp.toFNNArch.contDiff_eval h.toFNNArch

/-- Non-augmented classification (`n_l ≤ m_l ≤ n_{l-1}` for all `l`) for an MLP architecture. -/
def IsNonAugmented {n_in n_out L : ℕ} (mlp : MLPArch n_in n_out L) : Prop :=
  ∀ l : Fin (L + 2),
    outDim n_out mlp.hiddenWidth l ≤ mlp.interDim l ∧
      mlp.interDim l ≤ inDim n_in mlp.hiddenWidth l

@[simp, grind =]
lemma isNonAugmented_iff {n_in n_out L : ℕ} {mlp : MLPArch n_in n_out L} :
    mlp.IsNonAugmented ↔ ∀ l : Fin (L + 2),
      outDim n_out mlp.hiddenWidth l ≤ mlp.interDim l ∧
        mlp.interDim l ≤ inDim n_in mlp.hiddenWidth l := Iff.rfl

theorem IsNonAugmented.toFNNArch {n_in n_out L : ℕ} {mlp : MLPArch n_in n_out L}
    (h : mlp.IsNonAugmented) : mlp.toFNNArch.IsNonAugmented :=
  fun l ↦ (h l).1.trans (h l).2

end MLPArch

/-- Class `MLP^k_δ(ℝ^{n_in}, ℝ^{n_out})` of input-output maps realized by `C^k` MLPs. -/
def mlpClass (k : ℕ) (δ : ℝ) (n_in n_out : ℕ) : Set ((Fin n_in → ℝ) → (Fin n_out → ℝ)) :=
  {Φ | ∃ (L : ℕ) (mlp : MLPArch n_in n_out L),
    mlp.stepParam = δ ∧ mlp.IsRegular k ∧ Φ = mlp.eval}

@[simp, grind =] lemma mem_mlpClass_iff {k : ℕ} {δ : ℝ} {n_in n_out : ℕ}
    {Φ : (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    Φ ∈ mlpClass k δ n_in n_out ↔
      ∃ (L : ℕ) (mlp : MLPArch n_in n_out L),
        mlp.stepParam = δ ∧ mlp.IsRegular k ∧ Φ = mlp.eval := Iff.rfl

/-- Class `MLP^k_{δ,N}(ℝ^{n_in}, ℝ^{n_out})` of non-augmented `C^k` MLPs. -/
def nonAugmentedMlpClass (k : ℕ) (δ : ℝ) (n_in n_out : ℕ) :
    Set ((Fin n_in → ℝ) → (Fin n_out → ℝ)) :=
  {Φ | ∃ (L : ℕ) (mlp : MLPArch n_in n_out L),
    mlp.IsNonAugmented ∧ mlp.stepParam = δ ∧ mlp.IsRegular k ∧ Φ = mlp.eval}

@[simp, grind =] lemma mem_nonAugmentedMlpClass_iff {k : ℕ} {δ : ℝ} {n_in n_out : ℕ}
    {Φ : (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    Φ ∈ nonAugmentedMlpClass k δ n_in n_out ↔
      ∃ (L : ℕ) (mlp : MLPArch n_in n_out L),
        mlp.IsNonAugmented ∧ mlp.stepParam = δ ∧ mlp.IsRegular k ∧ Φ = mlp.eval := Iff.rfl

theorem nonAugmentedMlpClass_subset_mlpClass (k : ℕ) (δ : ℝ) (n_in n_out : ℕ) :
    nonAugmentedMlpClass k δ n_in n_out ⊆ mlpClass k δ n_in n_out := by
  rintro Φ ⟨L, mlp, -, hδ, hreg, rfl⟩
  exact ⟨L, mlp, hδ, hreg, rfl⟩

theorem mlpClass_subset_fnnClass (k : ℕ) (δ : ℝ) (n_in n_out : ℕ) :
    mlpClass k δ n_in n_out ⊆ fnnClass k δ n_in n_out := by
  rintro Φ ⟨L, mlp, hδ, hreg, rfl⟩
  exact ⟨L, mlp.toFNNArch, hδ, hreg.toFNNArch, rfl⟩

theorem nonAugmentedMlpClass_subset_nonAugmentedFnnClass (k : ℕ) (δ : ℝ) (n_in n_out : ℕ) :
    nonAugmentedMlpClass k δ n_in n_out ⊆ nonAugmentedFnnClass k δ n_in n_out := by
  rintro Φ ⟨L, mlp, hna, hδ, hreg, rfl⟩
  exact ⟨L, mlp.toFNNArch, hna.toFNNArch, hδ, hreg.toFNNArch, rfl⟩

/-! ### Matrix Rank Factorization and MLP Normal Form -/

/-- Rank factorization of any real `a × b` matrix `M` of rank `r := M.rank`: there exist full-rank
matrices `U ∈ ℝ^{a × r}` and `V ∈ ℝ^{r × b}` with `U * V = M` (including when `r = 0`). -/
theorem matrix_rank_factorization {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    ∃ (U : Matrix (Fin a) (Fin M.rank) ℝ) (V : Matrix (Fin M.rank) (Fin b) ℝ),
      U * V = M ∧ IsFullRank U ∧ IsFullRank V := by
  let B := Module.finBasis ℝ (LinearMap.range M.mulVecLin)
  let U : Matrix (Fin a) (Fin M.rank) ℝ := fun i k ↦ (B k : Fin a → ℝ) i
  let V : Matrix (Fin M.rank) (Fin b) ℝ := fun k j ↦
    B.repr ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ k
  have hUV : U * V = M := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum : ∑ k : Fin M.rank,
        B.repr ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ k • B k =
        ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ :=
      B.sum_repr _
    have hval := congr_fun (congrArg Subtype.val hsum) i
    rw [Submodule.coe_sum, Finset.sum_apply] at hval
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hval
    conv_rhs at hval =>
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
        Matrix.col_apply]
    exact (Finset.sum_congr rfl fun k _ ↦ mul_comm (U i k) (V k j)).trans hval
  have hr_le_a : M.rank ≤ a := Matrix.rank_le_height M
  have hr_le_b : M.rank ≤ b := Matrix.rank_le_width M
  have hU_le : U.rank ≤ M.rank := Matrix.rank_le_width U
  have hV_le : V.rank ≤ M.rank := Matrix.rank_le_height V
  have hr_le_U : M.rank ≤ U.rank := by
    conv_lhs => rw [← hUV]
    exact Matrix.rank_mul_le_left U V
  have hr_le_V : M.rank ≤ V.rank := by
    conv_lhs => rw [← hUV]
    exact Matrix.rank_mul_le_right U V
  refine ⟨U, V, hUV, ?_, ?_⟩
  · rw [isFullRank_iff, min_eq_right hr_le_a]; exact le_antisymm hU_le hr_le_U
  · rw [isFullRank_iff, min_eq_left hr_le_b]; exact le_antisymm hV_le hr_le_V

/-- Every `C^k` MLP whose outer boundary weights `W_0` and `W̃_{L+1}` have full rank is realized
by an equivalent `C^k` MLP in normal form whose every weight matrix has full rank. -/
theorem mlp_normal_form {n_in n_out L k : ℕ} (mlp : MLPArch n_in n_out L)
    (hreg : mlp.IsRegular k) (hW0 : IsFullRank (mlp.layerParams 0).W)
    (hWL : IsFullRank (mlp.layerParams (Fin.last (L + 1))).Wtilde) :
    ∃ mlpNF : MLPArch n_in n_out L,
      mlpNF.IsRegular k ∧ mlpNF.stepParam = mlp.stepParam ∧
        (∀ l : Fin (L + 2), (mlpNF.layerParams l).HasFullRankWeights) ∧
        ∀ x : Fin n_in → ℝ, mlpNF.eval x = mlp.eval x := by
  let P : (l : Fin (L + 1)) →
      Matrix (Fin (mlp.interDim l.succ)) (Fin (mlp.interDim l.castSucc)) ℝ := fun l ↦
    castMat rfl (inDim_succ_eq_outDim_castSucc n_in n_out mlp.hiddenWidth l)
      (mlp.layerParams l.succ).W * (mlp.layerParams l.castSucc).Wtilde
  let hid' : Fin (L + 1) → ℕ := fun l ↦ (P l).rank
  let U : (l : Fin (L + 1)) → Matrix (Fin (mlp.interDim l.succ)) (Fin (hid' l)) ℝ :=
    fun l ↦ Classical.choose (matrix_rank_factorization (P l))
  let V : (l : Fin (L + 1)) → Matrix (Fin (hid' l)) (Fin (mlp.interDim l.castSucc)) ℝ :=
    fun l ↦ Classical.choose (Classical.choose_spec (matrix_rank_factorization (P l)))
  have hUV : ∀ l : Fin (L + 1), U l * V l = P l ∧ IsFullRank (U l) ∧ IsFullRank (V l) :=
    fun l ↦ Classical.choose_spec (Classical.choose_spec (matrix_rank_factorization (P l)))
  let innerBlock : (l : Fin (L + 2)) →
      Matrix (Fin (mlp.interDim l)) (Fin (inDim n_in hid' l)) ℝ × (Fin (mlp.interDim l) → ℝ) :=
    Fin.cases
      (castMat rfl (inDim_zero n_in hid').symm (castMat rfl (inDim_zero n_in mlp.hiddenWidth)
        (mlp.layerParams 0).W), (mlp.layerParams 0).b)
      (fun l ↦
        (castMat rfl (inDim_succ n_in hid' l).symm (U l),
          mlp.stepParam • ((mlp.layerParams l.succ).W *ᵥ
            NeuralNetwork.castVec (inDim_succ_eq_outDim_castSucc n_in n_out mlp.hiddenWidth l)
              (mlp.layerParams l.castSucc).btilde) + (mlp.layerParams l.succ).b))
  let outerBlock : (l : Fin (L + 2)) →
      Matrix (Fin (outDim n_out hid' l)) (Fin (mlp.interDim l)) ℝ ×
        (Fin (outDim n_out hid' l) → ℝ) :=
    Fin.lastCases
      (castMat (outDim_last n_out hid').symm rfl
        (castMat (outDim_last n_out mlp.hiddenWidth) rfl
          (mlp.layerParams (Fin.last (L + 1))).Wtilde),
        NeuralNetwork.castVec (outDim_last n_out hid')
          (NeuralNetwork.castVec (outDim_last n_out mlp.hiddenWidth).symm
            (mlp.layerParams (Fin.last (L + 1))).btilde))
      (fun l ↦
        (castMat (outDim_castSucc n_out hid' l).symm rfl (V l), 0))
  let mlpNF : MLPArch n_in n_out L :=
    { stepParam := mlp.stepParam
      hiddenWidth := hid'
      interDim := mlp.interDim
      act := mlp.act
      layerParams := fun l ↦
        { W := (innerBlock l).1
          Wtilde := (outerBlock l).1
          b := (innerBlock l).2
          btilde := (outerBlock l).2 } }
  have hpre : ∀ (l : Fin (L + 2)) (x : Fin n_in → ℝ), mlpNF.preActAt l x = mlp.preActAt l x := by
    intro l x
    induction l using Fin.induction with
    | zero =>
      simp only [MLPArch.preActAt_zero, CanonicalLayer.preAct_def, mlpNF, innerBlock,
        Fin.cases_zero, castMat_mulVec, NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_rfl]
    | succ l ih =>
      have hstate : mlpNF.toFNNArch.stateAt l.castSucc x =
          mlp.stepParam • ((outerBlock l.castSucc).1 *ᵥ
            NeuralNetwork.multidimAct (mlp.act l.castSucc) (mlp.preActAt l.castSucc x)) := by
        rw [mlpNF.stateAt_eq_scaledOuterAffine l.castSucc x, NeuralNetwork.AffineLayer.eval_def]
        simp only [MLPArch.scaledOuterAffine, mlpNF, outerBlock, Fin.lastCases_castSucc, ih,
          smul_zero, add_zero, Matrix.smul_mulVec]
        rfl
      rw [MLPArch.preActAt_succ, MLPArch.preActAt_succ, CanonicalLayer.preAct_def,
        CanonicalLayer.preAct_def, hstate, mlp.stateAt_eq_scaledOuterAffine l.castSucc x,
        NeuralNetwork.AffineLayer.eval_def]
      simp only [mlpNF, innerBlock, outerBlock, Fin.cases_succ, Fin.lastCases_castSucc,
        MLPArch.scaledOuterAffine, NeuralNetwork.castVec_smul, NeuralNetwork.castVec_add,
        Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, castMat_mulVec,
        NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_rfl, Matrix.mulVec_mulVec, (hUV l).1]
      dsimp only [P]
      rw [← Matrix.mulVec_mulVec, castMat_mulVec, NeuralNetwork.castVec_rfl]
      abel
  refine ⟨mlpNF, hreg, rfl, fun l ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · cases l using Fin.cases with
    | zero =>
      simp only [mlpNF, innerBlock, Fin.cases_zero]
      rw [isFullRank_castMat, isFullRank_castMat]
      exact hW0
    | succ l =>
      simp only [mlpNF, innerBlock, Fin.cases_succ]
      rw [isFullRank_castMat]
      exact (hUV l).2.1
  · cases l using Fin.lastCases with
    | last =>
      simp only [mlpNF, outerBlock, Fin.lastCases_last]
      rw [isFullRank_castMat, isFullRank_castMat]
      exact hWL
    | cast l =>
      simp only [mlpNF, outerBlock, Fin.lastCases_castSucc]
      rw [isFullRank_castMat]
      exact (hUV l).2.2
  · rw [MLPArch.eval_def, FNNArch.eval_def, MLPArch.eval_def, FNNArch.eval_def,
      mlpNF.stateAt_eq_scaledOuterAffine (Fin.last (L + 1)) x,
      mlp.stateAt_eq_scaledOuterAffine (Fin.last (L + 1)) x, hpre (Fin.last (L + 1)) x,
      NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.AffineLayer.eval_def]
    ext i
    simp only [MLPArch.scaledOuterAffine, mlpNF, outerBlock, Fin.lastCases_last,
      Matrix.smul_mulVec, castMat_mulVec]
    rfl

/-! ### Equivalence Between Zero-Skip ResNets and FNNs / MLPs -/

private def resnetFnnParamDim {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (l : Fin (L + 2)) : ℕ :=
  if _ : 0 < l.val ∧ l.val ≤ L then net.paramDim ⟨l.val - 1, by omega⟩ else 0

private lemma resnetFnnParamDim_mid {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (j : Fin L) :
    resnetFnnParamDim net j.castSucc.succ = net.paramDim j := by
  have h : 0 < j.castSucc.succ.val ∧ j.castSucc.succ.val ≤ L := ⟨Nat.succ_pos _, j.isLt⟩
  dsimp only [resnetFnnParamDim]
  split_ifs with hcond
  · rfl
  · exact absurd h hcond

private lemma outDim_const_castSucc {n_out L : ℕ} (n_hid : ℕ) (l : Fin (L + 1)) :
    outDim n_out (fun _ : Fin (L + 1) ↦ n_hid) l.castSucc = n_hid := by
  simp

private lemma inDim_const_succ {n_in L : ℕ} (n_hid : ℕ) (l : Fin (L + 1)) :
    inDim n_in (fun _ : Fin (L + 1) ↦ n_hid) l.succ = n_hid := by
  simp

/-- Equivalence between ResNets with zero skip parameter (`ε = 0`) and FNNs of constant hidden
width `n_hid` (forward direction). -/
theorem prop_resnet_mlp_a {n_in n_hid n_out L k : ℕ} (net : ResNetArch n_in n_hid n_out L)
    (hε : net.skipParam = 0) (hδ : 0 < net.resParam) (hreg : net.IsRegular k) :
    ∃ fnn : FNNArch n_in n_out L,
      fnn.stepParam = net.resParam ∧ fnn.IsRegular k ∧
        (∀ l : Fin (L + 1), fnn.hiddenWidth l = n_hid) ∧
        ∀ x : Fin n_in → ℝ, fnn.eval x = net.eval x := by
  let hid : Fin (L + 1) → ℕ := fun _ ↦ n_hid
  let lfunc : (l : Fin (L + 2)) → (Fin (inDim n_in hid l) → ℝ) →
      (Fin (resnetFnnParamDim net l) → ℝ) → (Fin (outDim n_out hid l) → ℝ) :=
    fun l x v ↦
      if hl0 : l.val = 0 then
        have h0 : l = (0 : Fin (L + 1)).castSucc := Fin.ext (by simp [hl0])
        NeuralNetwork.castVec (by rw [h0]; exact outDim_const_castSucc n_hid 0)
          (net.resParam⁻¹ • net.inputMap
            (NeuralNetwork.castVec (by rw [h0]; exact (inDim_zero n_in hid).symm) x))
      else if hlL : l.val = L + 1 then
        have hL : l = (Fin.last L).succ := Fin.ext (by simp [hlL])
        NeuralNetwork.castVec
          (by rw [hL, ← fin_val_eq_last_succ]; exact outDim_last n_out hid)
          (net.resParam⁻¹ • net.outputMap
            (NeuralNetwork.castVec
              (by rw [hL]; exact (inDim_const_succ n_hid (Fin.last L)).symm) x))
      else
        have hmid : 0 < l.val ∧ l.val ≤ L := by omega
        let j : Fin L := ⟨l.val - 1, by omega⟩
        have hj_in : inDim n_in hid l = n_hid := by
          have : l = j.castSucc.succ := Fin.ext (by simp [j]; omega)
          rw [this]; exact inDim_const_succ n_hid j.castSucc
        have hj_out : outDim n_out hid l = n_hid := by
          have : l = j.succ.castSucc := Fin.ext (by simp [j]; omega)
          rw [this]; exact outDim_const_castSucc n_hid j.succ
        have hpd : resnetFnnParamDim net l = net.paramDim j := by
          have : l = j.castSucc.succ := Fin.ext (by simp [j]; omega)
          rw [this]; exact resnetFnnParamDim_mid net j
        NeuralNetwork.castVec hj_out
          (net.resFunc j (NeuralNetwork.castVec hj_in.symm x) (NeuralNetwork.castVec hpd.symm v))
  let fparams : (l : Fin (L + 2)) → Fin (resnetFnnParamDim net l) → ℝ := fun l ↦
    if hmid : 0 < l.val ∧ l.val ≤ L then
      let j : Fin L := ⟨l.val - 1, by omega⟩
      have hpd : resnetFnnParamDim net l = net.paramDim j := by
        have : l = j.castSucc.succ := Fin.ext (by simp [j]; omega)
        rw [this]; exact resnetFnnParamDim_mid net j
      NeuralNetwork.castVec hpd (net.params j)
    else 0
  let fnn : FNNArch n_in n_out L :=
    { stepParam := net.resParam
      hiddenWidth := hid
      paramDim := resnetFnnParamDim net
      layerFunc := lfunc
      params := fparams }
  have hreg_fnn : fnn.IsRegular k := by
    intro l
    by_cases hl0 : l.val = 0
    · have h0 : l = (0 : Fin (L + 1)).castSucc := Fin.ext (by simp [hl0])
      have hin0 : n_in = inDim n_in fnn.hiddenWidth l := by
        rw [h0]; exact (inDim_zero n_in hid).symm
      have hout0 : outDim n_out fnn.hiddenWidth l = n_hid := by
        rw [h0]; exact outDim_const_castSucc n_hid 0
      have hf : (fun x ↦ fnn.layerFunc l x (fnn.params l)) =
          fun x ↦ NeuralNetwork.castVec hout0
            (net.resParam⁻¹ • net.inputMap (NeuralNetwork.castVec hin0 x)) := by
        ext x i
        dsimp only [fnn, lfunc]
        split_ifs
        rfl
      rw [hf]
      exact ContDiff.comp (contDiff_castVec _)
        (ContDiff.const_smul _ (ContDiff.comp hreg.1 (contDiff_castVec _)))
    · by_cases hlL : l.val = L + 1
      · have hL : l = (Fin.last L).succ := Fin.ext (by simp [hlL])
        have hinL : n_hid = inDim n_in fnn.hiddenWidth l := by
          rw [hL]; exact (inDim_const_succ n_hid (Fin.last L)).symm
        have houtL : outDim n_out fnn.hiddenWidth l = n_out := by
          rw [hL, ← fin_val_eq_last_succ]; exact outDim_last n_out hid
        have hf : (fun x ↦ fnn.layerFunc l x (fnn.params l)) =
            fun x ↦ NeuralNetwork.castVec houtL
              (net.resParam⁻¹ • net.outputMap (NeuralNetwork.castVec hinL x)) := by
          ext x i
          dsimp only [fnn, lfunc]
          split_ifs
          rfl
        rw [hf]
        exact ContDiff.comp (contDiff_castVec _)
          (ContDiff.const_smul _ (ContDiff.comp hreg.2.1 (contDiff_castVec _)))
      · have hmid : 0 < l.val ∧ l.val ≤ L := by omega
        let j : Fin L := ⟨l.val - 1, by omega⟩
        have hj_in : n_hid = inDim n_in fnn.hiddenWidth l := by
          have : l = j.castSucc.succ := Fin.ext (by simp [j]; omega)
          rw [this]; exact (inDim_const_succ n_hid j.castSucc).symm
        have hj_out : outDim n_out fnn.hiddenWidth l = n_hid := by
          have : l = j.succ.castSucc := Fin.ext (by simp [j]; omega)
          rw [this]; exact outDim_const_castSucc n_hid j.succ
        have hf : (fun x ↦ fnn.layerFunc l x (fnn.params l)) =
            fun x ↦ NeuralNetwork.castVec hj_out
              (net.resFunc j (NeuralNetwork.castVec hj_in x) (net.params j)) := by
          ext x i
          dsimp only [fnn, lfunc, fparams]
          split_ifs
          simp only [NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_rfl]
          rfl
        rw [hf]
        exact ContDiff.comp (contDiff_castVec _)
          (ContDiff.comp (hreg.2.2 j) (contDiff_castVec _))
  have hstate : ∀ (m : Fin (L + 1)) (x : Fin n_in → ℝ),
      NeuralNetwork.castVec (outDim_const_castSucc n_hid m).symm (fnn.stateAt m.castSucc x) =
        net.hiddenAt m x := by
    intro m x
    induction m using Fin.induction with
    | zero =>
      rw [ResNetArch.hiddenAt_zero]
      change NeuralNetwork.castVec _ (fnn.stateAt 0 x) = _
      rw [FNNArch.stateAt_zero]
      have hl0 : (0 : Fin (L + 2)).val = 0 := rfl
      dsimp only [fnn, lfunc]
      split_ifs
      simp only [NeuralNetwork.castVec_smul, NeuralNetwork.castVec_castVec,
        NeuralNetwork.castVec_rfl, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
      rfl
    | succ j ih =>
      rw [ResNetArch.hiddenAt_succ, hε, zero_smul, zero_add]
      rw [castVec_outDim_eq (Fin.castSucc_succ j) (outDim_const_castSucc n_hid j.succ).symm
        (by rw [← Fin.castSucc_succ]; exact (outDim_const_castSucc n_hid j.succ).symm)
        (fun l ↦ fnn.stateAt l x)]
      rw [FNNArch.stateAt_succ, ← ih]
      have hl0 : j.castSucc.succ.val ≠ 0 := by simp
      have hlL : j.castSucc.succ.val ≠ L + 1 := by simp [Fin.val_castSucc]; omega
      have hmid : 0 < j.castSucc.succ.val ∧ j.castSucc.succ.val ≤ L :=
        ⟨Nat.succ_pos _, j.isLt⟩
      dsimp only [fnn, lfunc, fparams]
      split_ifs <;> try contradiction
      simp only [NeuralNetwork.castVec_smul, NeuralNetwork.castVec_castVec,
        NeuralNetwork.castVec_rfl]
      congr 1
  refine ⟨fnn, rfl, hreg_fnn, fun _ ↦ rfl, fun x ↦ ?_⟩
  rw [FNNArch.eval_def, ResNetArch.eval_def]
  rw [castVec_outDim_eq (fin_val_eq_last_succ L) (outDim_last n_out fnn.hiddenWidth).symm
    (by rw [← fin_val_eq_last_succ]; exact (outDim_last n_out fnn.hiddenWidth).symm)
    (fun l ↦ fnn.stateAt l x)]
  rw [FNNArch.stateAt_succ]
  have hl0 : ((Fin.last L).succ : Fin (L + 2)).val ≠ 0 := by simp
  have hlL : ((Fin.last L).succ : Fin (L + 2)).val = L + 1 := by simp
  dsimp only [fnn, lfunc]
  split_ifs <;> try contradiction
  simp only [NeuralNetwork.castVec_smul, NeuralNetwork.castVec_castVec,
    NeuralNetwork.castVec_rfl, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  rw [← hstate (Fin.last L) x]
  rfl

private lemma fnn_outDim_const_eq {n_out L n_hid : ℕ} {hid : Fin (L + 1) → ℕ}
    (hhid : ∀ l, hid l = n_hid) (l : Fin (L + 1)) :
    outDim n_out hid l.castSucc = n_hid := by
  simp [hhid l]

private lemma fnn_outDim_const_castSucc_succ {n_out L n_hid : ℕ} {hid : Fin (L + 1) → ℕ}
    (hhid : ∀ l, hid l = n_hid) (l : Fin L) :
    outDim n_out hid l.castSucc.succ = n_hid := by
  rw [← Fin.castSucc_succ]; exact fnn_outDim_const_eq hhid l.succ

private lemma fnn_inDim_const_eq {n_in L n_hid : ℕ} {hid : Fin (L + 1) → ℕ}
    (hhid : ∀ l, hid l = n_hid) (l : Fin (L + 1)) :
    inDim n_in hid l.succ = n_hid := by
  simp [hhid l]

/-- Equivalence between FNNs of constant hidden width `n_hid` and ResNets with zero skip
parameter (`ε = 0`) (reverse direction). -/
theorem prop_resnet_mlp_b {n_in n_hid n_out L k : ℕ} (fnn : FNNArch n_in n_out L)
    (hδ : 0 < fnn.stepParam) (hreg : fnn.IsRegular k)
    (hhid : ∀ l : Fin (L + 1), fnn.hiddenWidth l = n_hid) :
    ∃ net : ResNetArch n_in n_hid n_out L,
      net.skipParam = 0 ∧ net.resParam = fnn.stepParam ∧ 0 < net.resParam ∧
        net.IsRegular k ∧ ∀ x : Fin n_in → ℝ, net.eval x = fnn.eval x := by
  let net : ResNetArch n_in n_hid n_out L :=
    { skipParam := 0
      resParam := fnn.stepParam
      paramDim := fun l ↦ fnn.paramDim l.castSucc.succ
      inputMap := fun x ↦
        NeuralNetwork.castVec (fnn_outDim_const_eq hhid 0).symm (fnn.stateAt 0 x)
      outputMap := fun y ↦
        NeuralNetwork.castVec (outDim_last n_out fnn.hiddenWidth).symm
          (fnn.stepParam • fnn.layerFunc (Fin.last (L + 1))
            (NeuralNetwork.castVec (fnn_inDim_const_eq hhid (Fin.last L)) y)
            (fnn.params (Fin.last (L + 1))))
      resFunc := fun l h v ↦
        NeuralNetwork.castVec (fnn_outDim_const_eq hhid l.succ).symm
          (fnn.layerFunc l.castSucc.succ
            (NeuralNetwork.castVec (fnn_inDim_const_eq hhid l.castSucc) h) v)
      params := fun l ↦ fnn.params l.castSucc.succ }
  have hreg_net : net.IsRegular k := by
    refine ⟨?_, ?_, fun l ↦ ?_⟩
    · dsimp only [net]
      exact ContDiff.comp (contDiff_castVec _) (fnn.contDiff_stateAt hreg 0)
    · dsimp only [net]
      exact ContDiff.comp (contDiff_castVec _)
        (ContDiff.const_smul _ (ContDiff.comp (hreg (Fin.last (L + 1))) (contDiff_castVec _)))
    · dsimp only [net]
      exact ContDiff.comp (contDiff_castVec _)
        (ContDiff.comp (hreg l.castSucc.succ) (contDiff_castVec _))
  have hstate : ∀ (m : Fin (L + 1)) (x : Fin n_in → ℝ),
      net.hiddenAt m x =
        NeuralNetwork.castVec (fnn_outDim_const_eq hhid m).symm (fnn.stateAt m.castSucc x) := by
    intro m x
    induction m using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [ResNetArch.hiddenAt_succ, zero_smul, zero_add]
      rw [castVec_outDim_eq (Fin.castSucc_succ j) (fnn_outDim_const_eq hhid j.succ).symm
        (fnn_outDim_const_castSucc_succ hhid j).symm (fun l ↦ fnn.stateAt l x)]
      rw [FNNArch.stateAt_succ, ih]
      dsimp only [net]
      simp only [NeuralNetwork.castVec_smul, NeuralNetwork.castVec_castVec]
  refine ⟨net, rfl, rfl, hδ, hreg_net, fun x ↦ ?_⟩
  rw [ResNetArch.eval_def, FNNArch.eval_def]
  rw [castVec_outDim_eq (fin_val_eq_last_succ L) (outDim_last n_out fnn.hiddenWidth).symm
    (by rw [← fin_val_eq_last_succ]; exact (outDim_last n_out fnn.hiddenWidth).symm)
    (fun l ↦ fnn.stateAt l x)]
  rw [FNNArch.stateAt_succ, hstate (Fin.last L) x]
  dsimp only [net]
  simp only [NeuralNetwork.castVec_smul, NeuralNetwork.castVec_castVec]
  rfl

/-- Canonical specialization of `prop_resnet_mlp_a` for canonical ResNets with canonical
input/output maps and MLPs. -/
theorem canonical_prop_resnet_mlp_a {n_in n_hid n_out L k m₀ mL : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) (σ₀ σL : ℝ → ℝ)
    (θ₀ : CanonicalLayer n_in m₀ n_hid) (θL : CanonicalLayer n_hid mL n_out)
    (hε : cnet.skipParam = 0) (hδ : 0 < cnet.resParam) (hreg : cnet.IsRegular k)
    (hσ₀ : ContDiff ℝ k σ₀) (hσL : ContDiff ℝ k σL)
    (hin : cnet.inputMap = θ₀.eval σ₀) (hout : cnet.outputMap = θL.eval σL) :
    ∃ mlp : MLPArch n_in n_out L,
      mlp.stepParam = cnet.resParam ∧ mlp.IsRegular k ∧
        (∀ l : Fin (L + 1), mlp.hiddenWidth l = n_hid) ∧
        ∀ x : Fin n_in → ℝ, mlp.eval x = cnet.eval x := by
  let hid : Fin (L + 1) → ℕ := fun _ ↦ n_hid
  let mDim : Fin (L + 2) → ℕ := fun l ↦
    if hl0 : l.val = 0 then m₀
    else if hl : l.val ≤ L then cnet.interDim ⟨l.val - 1, by omega⟩
    else mL
  let σs : Fin (L + 2) → ℝ → ℝ := fun l ↦
    if hl0 : l.val = 0 then σ₀
    else if hl : l.val ≤ L then cnet.act ⟨l.val - 1, by omega⟩
    else σL
  let lParams : (l : Fin (L + 2)) →
      CanonicalLayer (inDim n_in hid l) (mDim l) (outDim n_out hid l) := fun l ↦
    if hl0 : l.val = 0 then
      have h0 : l = (0 : Fin (L + 1)).castSucc := Fin.ext (by simp [hl0])
      have hin0 : inDim n_in hid l = n_in := by rw [h0]; exact inDim_zero n_in hid
      have hout0 : outDim n_out hid l = n_hid := by
        rw [h0]; exact outDim_const_castSucc n_hid 0
      have hm0 : mDim l = m₀ := by
        dsimp only [mDim]; split_ifs; rfl
      { W := castMat hm0.symm hin0.symm θ₀.W
        Wtilde := castMat hout0.symm hm0.symm (cnet.resParam⁻¹ • θ₀.Wtilde)
        b := NeuralNetwork.castVec hm0 θ₀.b
        btilde := NeuralNetwork.castVec hout0 (cnet.resParam⁻¹ • θ₀.btilde) }
    else if hl : l.val ≤ L then
      let j : Fin L := ⟨l.val - 1, by omega⟩
      have hj_in : inDim n_in hid l = n_hid := by
        have h : l = j.castSucc.succ := Fin.ext (by simp [j]; omega)
        rw [h]; exact inDim_const_succ n_hid j.castSucc
      have hj_out : outDim n_out hid l = n_hid := by
        have h : l = j.succ.castSucc := Fin.ext (by simp [j]; omega)
        rw [h]; exact outDim_const_castSucc n_hid j.succ
      have hmj : mDim l = cnet.interDim j := by
        dsimp only [mDim]; split_ifs; rfl
      { W := castMat hmj.symm hj_in.symm (cnet.layerParams j).W
        Wtilde := castMat hj_out.symm hmj.symm (cnet.layerParams j).Wtilde
        b := NeuralNetwork.castVec hmj (cnet.layerParams j).b
        btilde := NeuralNetwork.castVec hj_out (cnet.layerParams j).btilde }
    else
      have hL : l = (Fin.last L).succ := Fin.ext (by simp; omega)
      have hinL : inDim n_in hid l = n_hid := by
        rw [hL]; exact inDim_const_succ n_hid (Fin.last L)
      have houtL : outDim n_out hid l = n_out := by
        rw [hL, ← fin_val_eq_last_succ]; exact outDim_last n_out hid
      have hmL : mDim l = mL := by
        dsimp only [mDim]; split_ifs; rfl
      { W := castMat hmL.symm hinL.symm θL.W
        Wtilde := castMat houtL.symm hmL.symm (cnet.resParam⁻¹ • θL.Wtilde)
        b := NeuralNetwork.castVec hmL θL.b
        btilde := NeuralNetwork.castVec houtL (cnet.resParam⁻¹ • θL.btilde) }
  let mlp : MLPArch n_in n_out L :=
    { stepParam := cnet.resParam
      hiddenWidth := hid
      interDim := mDim
      act := σs
      layerParams := lParams }
  have hreg_mlp : mlp.IsRegular k := by
    intro l
    by_cases hl0 : l.val = 0
    · dsimp only [mlp, σs]
      split_ifs; exact hσ₀
    · by_cases hl : l.val ≤ L
      · dsimp only [mlp, σs]
        split_ifs; exact hreg.2.2 _
      · dsimp only [mlp, σs]
        split_ifs; exact hσL
  have heval0 : ∀ x : Fin n_in → ℝ,
      (mlp.layerParams 0).eval (mlp.act 0) (NeuralNetwork.castVec (inDim_zero n_in hid) x) =
        NeuralNetwork.castVec (outDim_const_castSucc (n_out := n_out) (L := L) n_hid 0)
          (cnet.resParam⁻¹ • θ₀.eval σ₀ x) := by
    intro x
    have hl0 : (0 : Fin (L + 2)).val = 0 := rfl
    dsimp only [mlp, lParams, σs]
    split_ifs
    rw [canonicalLayer_cast_eval]
    · simp only [NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_rfl]
      rfl
    · exact inDim_zero n_in hid
  have hevalMid : ∀ (j : Fin L) (z : Fin (inDim n_in hid j.castSucc.succ) → ℝ),
      (mlp.layerParams j.castSucc.succ).eval (mlp.act j.castSucc.succ) z =
        NeuralNetwork.castVec
          (fnn_outDim_const_castSucc_succ (n_out := n_out) (hid := hid) (fun _ ↦ rfl) j)
          ((cnet.layerParams j).eval (cnet.act j)
            (NeuralNetwork.castVec (inDim_const_succ (n_in := n_in) n_hid j.castSucc).symm z)) := by
    intro j z
    have hl0 : j.castSucc.succ.val ≠ 0 := by simp
    have hl : j.castSucc.succ.val ≤ L := j.isLt
    dsimp only [mlp, lParams, σs]
    split_ifs <;> try contradiction
    have hj_eq : (⟨j.castSucc.succ.val - 1, by omega⟩ : Fin L) = j := by
      ext; simp [Fin.val_castSucc]
    have hj_in : inDim n_in hid j.castSucc.succ = n_hid := inDim_const_succ n_hid j.castSucc
    have hj_out : outDim n_out hid j.castSucc.succ = n_hid :=
      fnn_outDim_const_castSucc_succ (n_out := n_out) (hid := hid) (fun _ ↦ rfl) j
    have hm_eq : mDim j.castSucc.succ = cnet.interDim ⟨j.castSucc.succ.val - 1, by omega⟩ := by
      dsimp only [mDim]; split_ifs; rfl
    rw [canonicalLayer_cast_eval_unscaled hj_in hm_eq hj_out]
    have hlayer := congrArg
      (fun l : Fin L ↦ (cnet.layerParams l).eval (cnet.act l)
        (NeuralNetwork.castVec
          (inDim_const_succ (n_in := n_in) n_hid j.castSucc).symm z)) hj_eq
    simpa only [NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_rfl] using
      congrArg (NeuralNetwork.castVec
        (fnn_outDim_const_castSucc_succ (n_out := n_out) (hid := hid) (fun _ ↦ rfl) j))
        hlayer
  have hevalLast : ∀ y : Fin (inDim n_in hid (Fin.last (L + 1))) → ℝ,
      (mlp.layerParams (Fin.last (L + 1))).eval (mlp.act (Fin.last (L + 1))) y =
        NeuralNetwork.castVec (outDim_last n_out hid)
          (cnet.resParam⁻¹ • θL.eval σL
            (NeuralNetwork.castVec
              (inDim_const_succ (n_in := n_in) n_hid (Fin.last L)).symm y)) := by
    intro y
    have hl0 : (Fin.last (L + 1) : Fin (L + 2)).val ≠ 0 := by simp
    have hl : ¬ (Fin.last (L + 1) : Fin (L + 2)).val ≤ L := by simp
    dsimp only [mlp, lParams, σs]
    split_ifs <;> try contradiction
    rw [canonicalLayer_cast_eval]
    rfl
  have hhid' : ∀ l : Fin (L + 1), mlp.toFNNArch.hiddenWidth l = n_hid := fun _ ↦ rfl
  have hstate : ∀ (m : Fin (L + 1)) (x : Fin n_in → ℝ),
      NeuralNetwork.castVec (fnn_outDim_const_eq hhid' m).symm
          (mlp.toFNNArch.stateAt m.castSucc x) =
        cnet.toResNetArch.hiddenAt m x := by
    intro m x
    induction m using Fin.induction with
    | zero =>
      rw [ResNetArch.hiddenAt_zero, CanonicalResNetArch.toResNetArch_inputMap, hin]
      have h0 : mlp.toFNNArch.stateAt 0 x = cnet.resParam •
          NeuralNetwork.castVec (fnn_outDim_const_eq hhid' 0)
            (cnet.resParam⁻¹ • θ₀.eval σ₀ x) := by
        rw [FNNArch.stateAt_zero, MLPArch.toFNNArch_stepParam]
        have hlay : mlp.toFNNArch.layerFunc 0
            (NeuralNetwork.castVec (inDim_zero n_in mlp.toFNNArch.hiddenWidth) x)
            (mlp.toFNNArch.params 0) =
            (mlp.layerParams 0).eval (mlp.act 0)
              (NeuralNetwork.castVec (inDim_zero n_in hid) x) :=
          mlp.toFNNArch_layerFunc_params 0 _
        exact congrArg (cnet.resParam • ·) (hlay.trans (heval0 x))
      refine (congrArg (NeuralNetwork.castVec (fnn_outDim_const_eq hhid' 0).symm) h0).trans ?_
      simp only [NeuralNetwork.castVec_smul, NeuralNetwork.castVec_castVec,
        NeuralNetwork.castVec_rfl, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    | succ j ih =>
      rw [ResNetArch.hiddenAt_succ, cnet.toResNetArch_skipParam, hε, zero_smul, zero_add,
        cnet.toResNetArch_resParam, CanonicalResNetArch.toResNetArch_resFunc_params]
      rw [castVec_outDim_eq (Fin.castSucc_succ j) (fnn_outDim_const_eq hhid' j.succ).symm
        (fnn_outDim_const_castSucc_succ hhid' j).symm
        (fun l ↦ mlp.toFNNArch.stateAt l x)]
      have hj_st : mlp.toFNNArch.stateAt j.castSucc.succ x = cnet.resParam •
          NeuralNetwork.castVec (fnn_outDim_const_castSucc_succ hhid' j)
            ((cnet.layerParams j).eval (cnet.act j)
              (NeuralNetwork.castVec (inDim_const_succ (n_in := n_in) n_hid j.castSucc).symm
                (NeuralNetwork.castVec
                  (inDim_succ_eq_outDim_castSucc n_in n_out mlp.toFNNArch.hiddenWidth
                    j.castSucc)
                  (mlp.toFNNArch.stateAt j.castSucc.castSucc x)))) := by
        rw [FNNArch.stateAt_succ, MLPArch.toFNNArch_stepParam]
        have hlay : mlp.toFNNArch.layerFunc j.castSucc.succ
            (NeuralNetwork.castVec
              (inDim_succ_eq_outDim_castSucc n_in n_out mlp.toFNNArch.hiddenWidth j.castSucc)
              (mlp.toFNNArch.stateAt j.castSucc.castSucc x))
            (mlp.toFNNArch.params j.castSucc.succ) =
            (mlp.layerParams j.castSucc.succ).eval (mlp.act j.castSucc.succ)
              (NeuralNetwork.castVec
                (inDim_succ_eq_outDim_castSucc n_in n_out hid j.castSucc)
                (mlp.toFNNArch.stateAt j.castSucc.castSucc x)) :=
          mlp.toFNNArch_layerFunc_params j.castSucc.succ _
        exact congrArg (cnet.resParam • ·) (hlay.trans (hevalMid j _))
      refine (congrArg
        (NeuralNetwork.castVec (fnn_outDim_const_castSucc_succ hhid' j).symm) hj_st).trans ?_
      simp only [NeuralNetwork.castVec_smul, NeuralNetwork.castVec_castVec,
        NeuralNetwork.castVec_rfl]
      congr 2
  refine ⟨mlp, rfl, hreg_mlp, fun _ ↦ rfl, fun x ↦ ?_⟩
  rw [MLPArch.eval_def, FNNArch.eval_def, CanonicalResNetArch.eval_def, ResNetArch.eval_def,
    CanonicalResNetArch.toResNetArch_outputMap, hout]
  rw [castVec_outDim_eq (fin_val_eq_last_succ L) (outDim_last n_out mlp.toFNNArch.hiddenWidth).symm
    (by rw [← fin_val_eq_last_succ]; exact (outDim_last n_out mlp.toFNNArch.hiddenWidth).symm)
    (fun l ↦ mlp.toFNNArch.stateAt l x)]
  have hlast_st : mlp.toFNNArch.stateAt (Fin.last L).succ x = cnet.resParam •
      NeuralNetwork.castVec (outDim_last n_out mlp.toFNNArch.hiddenWidth)
        (cnet.resParam⁻¹ • θL.eval σL
          (NeuralNetwork.castVec (inDim_const_succ (n_in := n_in) n_hid (Fin.last L)).symm
            (NeuralNetwork.castVec
              (inDim_succ_eq_outDim_castSucc n_in n_out mlp.toFNNArch.hiddenWidth (Fin.last L))
              (mlp.toFNNArch.stateAt (Fin.last L).castSucc x)))) := by
    rw [FNNArch.stateAt_succ, MLPArch.toFNNArch_stepParam]
    have hlay : mlp.toFNNArch.layerFunc (Fin.last L).succ
        (NeuralNetwork.castVec
          (inDim_succ_eq_outDim_castSucc n_in n_out mlp.toFNNArch.hiddenWidth (Fin.last L))
          (mlp.toFNNArch.stateAt (Fin.last L).castSucc x))
        (mlp.toFNNArch.params (Fin.last L).succ) =
        (mlp.layerParams (Fin.last (L + 1))).eval (mlp.act (Fin.last (L + 1)))
          (NeuralNetwork.castVec
            (inDim_succ_eq_outDim_castSucc n_in n_out hid (Fin.last L))
            (mlp.toFNNArch.stateAt (Fin.last L).castSucc x)) :=
      mlp.toFNNArch_layerFunc_params (Fin.last (L + 1)) _
    exact congrArg (cnet.resParam • ·) (hlay.trans (hevalLast _))
  refine (congrArg (NeuralNetwork.castVec (outDim_last n_out mlp.toFNNArch.hiddenWidth).symm)
    hlast_st).trans ?_
  simp only [NeuralNetwork.castVec_smul, NeuralNetwork.castVec_castVec,
    NeuralNetwork.castVec_rfl, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  rw [← hstate (Fin.last L) x]
  rfl

/-- Canonical specialization of `prop_resnet_mlp_b` for MLPs of constant hidden width `n_hid` and
canonical ResNets with canonical input/output maps. -/
theorem canonical_prop_resnet_mlp_b {n_in n_hid n_out L k : ℕ}
    (mlp : MLPArch n_in n_out L) (hδ : 0 < mlp.stepParam) (hreg : mlp.IsRegular k)
    (hhid : ∀ l : Fin (L + 1), mlp.hiddenWidth l = n_hid) :
    ∃ (cnet : CanonicalResNetArch n_in n_hid n_out L) (σ₀ σL : ℝ → ℝ)
      (θ₀ : CanonicalLayer n_in (mlp.interDim 0) n_hid)
      (θL : CanonicalLayer n_hid (mlp.interDim (Fin.last (L + 1))) n_out),
      ContDiff ℝ k σ₀ ∧ ContDiff ℝ k σL ∧
        cnet.inputMap = θ₀.eval σ₀ ∧ cnet.outputMap = θL.eval σL ∧
        cnet.skipParam = 0 ∧ cnet.resParam = mlp.stepParam ∧ 0 < cnet.resParam ∧
        cnet.IsRegular k ∧ ∀ x : Fin n_in → ℝ, cnet.eval x = mlp.eval x := by
  let σ₀ : ℝ → ℝ := mlp.act 0
  let σL : ℝ → ℝ := mlp.act (Fin.last (L + 1))
  let θ₀ : CanonicalLayer n_in (mlp.interDim 0) n_hid :=
    { W := castMat rfl (inDim_zero n_in mlp.hiddenWidth) (mlp.layerParams 0).W
      Wtilde := castMat (fnn_outDim_const_eq hhid 0) rfl
        (mlp.stepParam • (mlp.layerParams 0).Wtilde)
      b := (mlp.layerParams 0).b
      btilde := NeuralNetwork.castVec (fnn_outDim_const_eq hhid 0).symm
        (mlp.stepParam • (mlp.layerParams 0).btilde) }
  let θL : CanonicalLayer n_hid (mlp.interDim (Fin.last (L + 1))) n_out :=
    { W := castMat rfl (fnn_inDim_const_eq hhid (Fin.last L))
        (mlp.layerParams (Fin.last (L + 1))).W
      Wtilde := castMat (outDim_last n_out mlp.hiddenWidth) rfl
        (mlp.stepParam • (mlp.layerParams (Fin.last (L + 1))).Wtilde)
      b := (mlp.layerParams (Fin.last (L + 1))).b
      btilde := NeuralNetwork.castVec (outDim_last n_out mlp.hiddenWidth).symm
        (mlp.stepParam • (mlp.layerParams (Fin.last (L + 1))).btilde) }
  let cnet : CanonicalResNetArch n_in n_hid n_out L :=
    { skipParam := 0
      resParam := mlp.stepParam
      interDim := fun l ↦ mlp.interDim l.castSucc.succ
      inputMap := θ₀.eval σ₀
      outputMap := θL.eval σL
      act := fun l ↦ mlp.act l.castSucc.succ
      layerParams := fun l ↦
        { W := castMat rfl (fnn_inDim_const_eq hhid l.castSucc)
            (mlp.layerParams l.castSucc.succ).W
          Wtilde := castMat (fnn_outDim_const_castSucc_succ hhid l) rfl
            (mlp.layerParams l.castSucc.succ).Wtilde
          b := (mlp.layerParams l.castSucc.succ).b
          btilde := NeuralNetwork.castVec (fnn_outDim_const_castSucc_succ hhid l).symm
            (mlp.layerParams l.castSucc.succ).btilde } }
  have hσ₀ : ContDiff ℝ k σ₀ := hreg 0
  have hσL : ContDiff ℝ k σL := hreg (Fin.last (L + 1))
  have hreg_cnet : cnet.IsRegular k :=
    ⟨θ₀.contDiff_eval hσ₀, θL.contDiff_eval hσL, fun l ↦ hreg l.castSucc.succ⟩
  have hhid' : ∀ l : Fin (L + 1), mlp.toFNNArch.hiddenWidth l = n_hid := hhid
  have hθ₀_eval : ∀ x : Fin n_in → ℝ,
      θ₀.eval σ₀ x =
        NeuralNetwork.castVec (fnn_outDim_const_eq hhid' 0).symm (mlp.toFNNArch.stateAt 0 x) := by
    intro x
    rw [FNNArch.stateAt_zero, MLPArch.toFNNArch_stepParam]
    refine (canonicalLayer_cast_eval (inDim_zero n_in mlp.hiddenWidth).symm rfl
      (fnn_outDim_const_eq hhid 0).symm mlp.stepParam σ₀ (mlp.layerParams 0) x).trans ?_
    exact congrArg (NeuralNetwork.castVec (fnn_outDim_const_eq hhid 0).symm)
      (congrArg (mlp.stepParam • ·) (mlp.toFNNArch_layerFunc_params 0 _).symm)
  have hstate : ∀ (m : Fin (L + 1)) (x : Fin n_in → ℝ),
      cnet.toResNetArch.hiddenAt m x =
        NeuralNetwork.castVec (fnn_outDim_const_eq hhid' m).symm
          (mlp.toFNNArch.stateAt m.castSucc x) := by
    intro m x
    induction m using Fin.induction with
    | zero =>
      rw [ResNetArch.hiddenAt_zero, CanonicalResNetArch.toResNetArch_inputMap]
      exact hθ₀_eval x
    | succ j ih =>
      rw [ResNetArch.hiddenAt_succ, cnet.toResNetArch_skipParam, zero_smul, zero_add,
        cnet.toResNetArch_resParam, CanonicalResNetArch.toResNetArch_resFunc_params]
      rw [castVec_outDim_eq (Fin.castSucc_succ j) (fnn_outDim_const_eq hhid' j.succ).symm
        (fnn_outDim_const_castSucc_succ hhid' j).symm (fun l ↦ mlp.toFNNArch.stateAt l x)]
      rw [FNNArch.stateAt_succ, MLPArch.toFNNArch_stepParam, NeuralNetwork.castVec_smul]
      congr 1
      rw [ih]
      have hc := canonicalLayer_cast_eval_unscaled (fnn_inDim_const_eq hhid j.castSucc).symm rfl
        (fnn_outDim_const_castSucc_succ hhid j).symm (mlp.act j.castSucc.succ)
        (mlp.layerParams j.castSucc.succ)
        (NeuralNetwork.castVec (fnn_outDim_const_eq hhid' j.castSucc).symm
          (mlp.toFNNArch.stateAt j.castSucc.castSucc x))
      simp only [NeuralNetwork.castVec_rfl] at hc
      dsimp only [cnet]
      rw [hc]
      exact congrArg (NeuralNetwork.castVec (fnn_outDim_const_castSucc_succ hhid j).symm)
        (mlp.toFNNArch_layerFunc_params j.castSucc.succ _).symm
  refine ⟨cnet, σ₀, σL, θ₀, θL, hσ₀, hσL, rfl, rfl, rfl, rfl, hδ, hreg_cnet, fun x ↦ ?_⟩
  rw [CanonicalResNetArch.eval_def, ResNetArch.eval_def,
    CanonicalResNetArch.toResNetArch_outputMap, MLPArch.eval_def, FNNArch.eval_def]
  rw [castVec_outDim_eq (fin_val_eq_last_succ L)
    (outDim_last n_out mlp.toFNNArch.hiddenWidth).symm
    (by rw [← fin_val_eq_last_succ]; exact (outDim_last n_out mlp.toFNNArch.hiddenWidth).symm)
    (fun l ↦ mlp.toFNNArch.stateAt l x)]
  rw [FNNArch.stateAt_succ, MLPArch.toFNNArch_stepParam, hstate (Fin.last L) x]
  have hc := canonicalLayer_cast_eval (fnn_inDim_const_eq hhid (Fin.last L)).symm rfl
    (outDim_last n_out mlp.hiddenWidth).symm mlp.stepParam σL
    (mlp.layerParams (Fin.last (L + 1)))
    (NeuralNetwork.castVec (fnn_outDim_const_eq hhid' (Fin.last L)).symm
      (mlp.toFNNArch.stateAt (Fin.last L).castSucc x))
  simp only [NeuralNetwork.castVec_rfl] at hc
  dsimp only [cnet]
  rw [hc]
  have hlay : (mlp.layerParams (Fin.last (L + 1))).eval σL
      (NeuralNetwork.castVec
        (inDim_succ_eq_outDim_castSucc n_in n_out mlp.hiddenWidth (Fin.last L))
        (mlp.toFNNArch.stateAt (Fin.last L).castSucc x)) =
      mlp.toFNNArch.layerFunc (Fin.last L).succ
        (NeuralNetwork.castVec
          (inDim_succ_eq_outDim_castSucc n_in n_out mlp.toFNNArch.hiddenWidth (Fin.last L))
          (mlp.toFNNArch.stateAt (Fin.last L).castSucc x))
        (mlp.toFNNArch.params (Fin.last L).succ) :=
    (mlp.toFNNArch_layerFunc_params (Fin.last L).succ _).symm
  exact congrArg (NeuralNetwork.castVec (outDim_last n_out mlp.hiddenWidth).symm)
    (congrArg (mlp.stepParam • ·) hlay)

end Papers.arxiv_2603_28591
