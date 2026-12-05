/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Dittrich, Oliver Potocki, Philipp
   Grohs, "The Information-Theoretic Benefit of Shared Representations under Orthogonality
   Constraints", arXiv:2606.16028 (v1), https://arxiv.org/abs/2606.16028v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.JumpRelu
public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic
public import Papers.arxiv_2606_16028.Basis

import Mathlib.Tactic.Positivity

/-!
# Heaviside Networks for Absolute Value and Pointwise Multiplication

Defines shallow and skip-connected Heaviside neural networks built on `NeuralNetwork.AffineLayer`
and `NeuralNetwork.heaviside`, finite-bit weight quantization bounds, the recursive step
approximation `\Psi_K` to `|x|` on `[-1, 1]`, and the width-`12`, depth-`O(S^2)` Heaviside
product network (`thm:product`) together with its `[-1, 1]^2` rescaling.

## Main declarations

* `Papers.arxiv_2606_16028.ShallowHeavisideNet`,
  `Papers.arxiv_2606_16028.SkipHeavisideNet`: 1-hidden-layer and deep skip-connected Heaviside
  neural networks built on `NeuralNetwork.AffineLayer`.
* `Papers.arxiv_2606_16028.QuantizedParams`, `Papers.arxiv_2606_16028.quantizedRealizeSet`,
  `Papers.arxiv_2606_16028.ncard_quantizedRealizeSet_le`: finite-bit weight counting bound
  `≤ 2^(w * W)`.
* `Papers.arxiv_2606_16028.sigma1`, `Papers.arxiv_2606_16028.sigma2`,
  `Papers.arxiv_2606_16028.oddSawtooth`, `Papers.arxiv_2606_16028.psiSym`,
  `Papers.arxiv_2606_16028.psiApprox`, `Papers.arxiv_2606_16028.absHeavisideNet`:
  step approximation to `|x|` on `[-1, 1]` and its width-`4`, depth-`K` realization.
* `Papers.arxiv_2606_16028.prodHeavisideNet`, `Papers.arxiv_2606_16028.thm_product`,
  `Papers.arxiv_2606_16028.mulScaledHeavisideNet`: width-`12`, depth-`≤ 2 * S^2 + 2` Heaviside
  product networks on `[0, 1]^2` and `[-1, 1]^2`.

## Source correspondence

* `main.tex` (Section 4, `fig:abs_approx_functions`,
  `fig:abs_approx`, `thm:product`, lines 1255–1390; quantized counting in `thm:network_gap`,
  lines 1455–1480).

## Formalization Notes

None in this module (in `main.tex` line 1371 the proof writes `2^{-K-1}` for `|1| - \Psi_K(1)`
while `\Psi_K = \sum_{l=0}^{K-1} 2^{-l-1} \psi_l` has `|1| - \Psi_K(1) = 2^{-K}`; this factor-of-2
slip leaves the `O(S 2^{-S})` bound of `thm:product` intact).
-/

public section

namespace Papers.arxiv_2606_16028

open NeuralNetwork

/-! ### 1. Network Models and Quantized Parameter Counting -/

/-- Shallow (1-hidden-layer) Heaviside neural network with input dimension `dIn`, hidden width
`width`, and output dimension `dOut`. -/
@[ext]
structure ShallowHeavisideNet (dIn width dOut : ℕ) where
  /-- Affine transformation from inputs to the hidden Heaviside layer. -/
  hidden : AffineLayer dIn width
  /-- Affine readout layer from the hidden activations to outputs. -/
  out : AffineLayer width dOut

namespace ShallowHeavisideNet

/-- Evaluate a shallow Heaviside network at `x : Fin dIn → ℝ`. -/
noncomputable def eval {dIn width dOut : ℕ} (N : ShallowHeavisideNet dIn width dOut)
    (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  N.out.eval (multidimAct heaviside (N.hidden.eval x))

lemma eval_def {dIn width dOut : ℕ} (N : ShallowHeavisideNet dIn width dOut)
    (x : Fin dIn → ℝ) :
    N.eval x = N.out.eval (multidimAct heaviside (N.hidden.eval x)) := by
  rw [eval]

/-- Total scalar parameter count of a shallow Heaviside network. -/
def paramCount {dIn width dOut : ℕ} (N : ShallowHeavisideNet dIn width dOut) : ℕ :=
  N.hidden.paramCount + N.out.paramCount

lemma paramCount_eq {dIn width dOut : ℕ} (N : ShallowHeavisideNet dIn width dOut) :
    N.paramCount = width * (dIn + 1) + dOut * (width + 1) := by
  simp [paramCount]

end ShallowHeavisideNet

/-- Mixed layer activation applying `heaviside` to the first `hWidth` neuron coordinates and the
identity to the remaining `sWidth` skip-connection coordinates. -/
noncomputable def mixedHeaviside (hWidth sWidth : ℕ) (v : Fin (hWidth + sWidth) → ℝ) :
    Fin (hWidth + sWidth) → ℝ :=
  fun i ↦ if i.val < hWidth then heaviside (v i) else v i

lemma mixedHeaviside_def (hWidth sWidth : ℕ) (v : Fin (hWidth + sWidth) → ℝ) :
    mixedHeaviside hWidth sWidth v =
      fun i ↦ if i.val < hWidth then heaviside (v i) else v i := by
  ext i
  rw [mixedHeaviside]

@[simp, grind =]
lemma mixedHeaviside_apply (hWidth sWidth : ℕ) (v : Fin (hWidth + sWidth) → ℝ)
    (i : Fin (hWidth + sWidth)) :
    mixedHeaviside hWidth sWidth v i = if i.val < hWidth then heaviside (v i) else v i := by
  rw [mixedHeaviside]

lemma mixedHeaviside_castAdd (hWidth sWidth : ℕ) (v : Fin (hWidth + sWidth) → ℝ)
    (i : Fin hWidth) :
    mixedHeaviside hWidth sWidth v (Fin.castAdd sWidth i) =
      heaviside (v (Fin.castAdd sWidth i)) := by
  simp [i.isLt]

lemma mixedHeaviside_natAdd (hWidth sWidth : ℕ) (v : Fin (hWidth + sWidth) → ℝ)
    (j : Fin sWidth) :
    mixedHeaviside hWidth sWidth v (Fin.natAdd hWidth j) = v (Fin.natAdd hWidth j) := by
  simp

/-- Deep Heaviside neural network with skip connections, built from `NeuralNetwork.AffineLayer`
where each hidden layer applies `heaviside` on `hWidth` neuron coordinates and passes `sWidth`
skip wires linearly. -/
inductive SkipHeavisideNet : ℕ → ℕ → Type
  /-- Final (or purely affine) layer `x ↦ outLayer.eval x`. -/
  | affine {dIn dOut : ℕ} (outLayer : AffineLayer dIn dOut) : SkipHeavisideNet dIn dOut
  /-- Hidden layer with `hWidth` Heaviside neurons and `sWidth` linear skip wires, followed by
  `tail`. -/
  | cons {dIn hWidth sWidth dOut : ℕ}
      (layer : AffineLayer dIn (hWidth + sWidth))
      (tail : SkipHeavisideNet (hWidth + sWidth) dOut) :
      SkipHeavisideNet dIn dOut

namespace SkipHeavisideNet

/-- Realization `(Fin dIn → ℝ) → (Fin dOut → ℝ)` of a `SkipHeavisideNet`. -/
noncomputable def eval : {dIn dOut : ℕ} → SkipHeavisideNet dIn dOut →
    (Fin dIn → ℝ) → (Fin dOut → ℝ)
  | _, _, affine outLayer, x => outLayer.eval x
  | _, _, cons (hWidth := h) (sWidth := s) layer tail, x =>
      tail.eval (mixedHeaviside h s (layer.eval x))

@[simp, grind =]
lemma eval_affine {dIn dOut : ℕ} (outLayer : AffineLayer dIn dOut) (x : Fin dIn → ℝ) :
    (affine outLayer).eval x = outLayer.eval x := by
  rw [eval]

@[simp, grind =]
lemma eval_cons {dIn hWidth sWidth dOut : ℕ}
    (layer : AffineLayer dIn (hWidth + sWidth))
    (tail : SkipHeavisideNet (hWidth + sWidth) dOut) (x : Fin dIn → ℝ) :
    (cons layer tail).eval x = tail.eval (mixedHeaviside hWidth sWidth (layer.eval x)) := by
  rw [eval]

/-- Number of hidden Heaviside layers (`0` for a purely affine network). -/
def depth : {dIn dOut : ℕ} → SkipHeavisideNet dIn dOut → ℕ
  | _, _, affine _ => 0
  | _, _, cons _ tail => tail.depth + 1

@[simp, grind =]
lemma depth_affine {dIn dOut : ℕ} (outLayer : AffineLayer dIn dOut) :
    (affine outLayer).depth = 0 := by
  rw [depth]

@[simp, grind =]
lemma depth_cons {dIn hWidth sWidth dOut : ℕ}
    (layer : AffineLayer dIn (hWidth + sWidth))
    (tail : SkipHeavisideNet (hWidth + sWidth) dOut) :
    (cons layer tail).depth = tail.depth + 1 := by
  rw [depth]

/-- Maximum number of Heaviside neurons per hidden layer. -/
def maxWidth : {dIn dOut : ℕ} → SkipHeavisideNet dIn dOut → ℕ
  | _, _, affine _ => 0
  | _, _, cons (hWidth := h) _ tail => max h tail.maxWidth

@[simp, grind =]
lemma maxWidth_affine {dIn dOut : ℕ} (outLayer : AffineLayer dIn dOut) :
    (affine outLayer).maxWidth = 0 := by
  rw [maxWidth]

@[simp, grind =]
lemma maxWidth_cons {dIn hWidth sWidth dOut : ℕ}
    (layer : AffineLayer dIn (hWidth + sWidth))
    (tail : SkipHeavisideNet (hWidth + sWidth) dOut) :
    (cons layer tail).maxWidth = max hWidth tail.maxWidth := by
  rw [maxWidth]

/-- Total scalar parameter count of all affine transformations in a `SkipHeavisideNet`. -/
def paramCount : {dIn dOut : ℕ} → SkipHeavisideNet dIn dOut → ℕ
  | _, _, affine outLayer => outLayer.paramCount
  | _, _, cons layer tail => layer.paramCount + tail.paramCount

/-- Precompose a `SkipHeavisideNet` with an input affine layer without increasing depth or
Heaviside width. -/
def prependAffine :
    {m k n : ℕ} → SkipHeavisideNet k n → AffineLayer m k → SkipHeavisideNet m n
  | _, _, _, affine outLayer, L => affine (outLayer.comp L)
  | _, _, _, cons layer tail, L => cons (layer.comp L) tail

@[simp]
lemma eval_prependAffine {m k n : ℕ} (N : SkipHeavisideNet k n) (L : AffineLayer m k)
    (x : Fin m → ℝ) : (N.prependAffine L).eval x = N.eval (L.eval x) := by
  cases N <;> simp [prependAffine]

@[simp]
lemma depth_prependAffine {m k n : ℕ} (N : SkipHeavisideNet k n) (L : AffineLayer m k) :
    (N.prependAffine L).depth = N.depth := by
  cases N <;> rfl

@[simp]
lemma maxWidth_prependAffine {m k n : ℕ} (N : SkipHeavisideNet k n) (L : AffineLayer m k) :
    (N.prependAffine L).maxWidth = N.maxWidth := by
  cases N <;> rfl

/-- Serial composition `N₁ ∘ N₂` fusing the output affine layer of `N₂` into the first affine
layer of `N₁`. -/
def comp {m k n : ℕ} (N₁ : SkipHeavisideNet k n) :
    SkipHeavisideNet m k → SkipHeavisideNet m n
  | affine outLayer => N₁.prependAffine outLayer
  | cons layer tail => cons layer (N₁.comp tail)

@[simp]
lemma eval_comp {m k n : ℕ} (N₁ : SkipHeavisideNet k n) (N₂ : SkipHeavisideNet m k)
    (x : Fin m → ℝ) : (N₁.comp N₂).eval x = N₁.eval (N₂.eval x) := by
  induction N₂ with
  | affine outLayer => simp [comp]
  | cons layer tail ih => simp [comp, ih]

@[simp]
lemma depth_comp {m k n : ℕ} (N₁ : SkipHeavisideNet k n) (N₂ : SkipHeavisideNet m k) :
    (N₁.comp N₂).depth = N₁.depth + N₂.depth := by
  induction N₂ with
  | affine outLayer => simp [comp]
  | cons layer tail ih => simp [comp, ih]; omega

@[simp]
lemma maxWidth_comp {m k n : ℕ} (N₁ : SkipHeavisideNet k n) (N₂ : SkipHeavisideNet m k) :
    (N₁.comp N₂).maxWidth = max N₁.maxWidth N₂.maxWidth := by
  induction N₂ with
  | affine outLayer => simp [comp]
  | cons layer tail ih =>
    simp only [comp, maxWidth_cons, ih]
    omega

end SkipHeavisideNet

section AffineBuilders

private def idAffine (d : ℕ) : AffineLayer d d where
  weight := 1
  bias := 0

private lemma eval_idAffine (d : ℕ) (x : Fin d → ℝ) : (idAffine d).eval x = x := by
  simp [idAffine, AffineLayer.eval_def]

private def permuteAffine {m n : ℕ} (f : Fin n → Fin m) : AffineLayer m n where
  weight := Matrix.of fun i j ↦ if j = f i then 1 else 0
  bias := 0

private lemma eval_permuteAffine {m n : ℕ} (f : Fin n → Fin m) (x : Fin m → ℝ) (i : Fin n) :
    (permuteAffine f).eval x i = x (f i) := by
  simp [permuteAffine, Matrix.mulVec, dotProduct]

private def blockAffine {m₁ n₁ m₂ n₂ : ℕ}
    (L₁ : AffineLayer m₁ n₁) (L₂ : AffineLayer m₂ n₂) :
    AffineLayer (m₁ + m₂) (n₁ + n₂) where
  weight := Matrix.of fun i j ↦
    Fin.addCases
      (fun i₁ ↦ Fin.addCases (fun j₁ ↦ L₁.weight i₁ j₁) (fun _ ↦ 0) j)
      (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ L₂.weight i₂ j₂) j) i
  bias := Fin.append L₁.bias L₂.bias

private lemma eval_blockAffine {m₁ n₁ m₂ n₂ : ℕ}
    (L₁ : AffineLayer m₁ n₁) (L₂ : AffineLayer m₂ n₂)
    (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ) :
    (blockAffine L₁ L₂).eval (Fin.append x₁ x₂) = Fin.append (L₁.eval x₁) (L₂.eval x₂) := by
  ext i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · simp [blockAffine, AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  · simp [blockAffine, AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

private def splitFirstIdx (h₁ s₁ h₂ s₂ : ℕ) :
    Fin ((h₁ + s₁) + (h₂ + s₂)) → Fin ((h₁ + h₂) + (s₁ + s₂)) :=
  Fin.addCases
    (fun i₁ ↦ Fin.addCases
      (fun a ↦ Fin.castAdd (s₁ + s₂) (Fin.castAdd h₂ a))
      (fun b ↦ Fin.natAdd (h₁ + h₂) (Fin.castAdd s₂ b)) i₁)
    (fun i₂ ↦ Fin.addCases
      (fun a ↦ Fin.castAdd (s₁ + s₂) (Fin.natAdd h₁ a))
      (fun b ↦ Fin.natAdd (h₁ + h₂) (Fin.natAdd s₁ b)) i₂)

private def mergeFirstIdx (h₁ s₁ h₂ s₂ : ℕ) :
    Fin ((h₁ + h₂) + (s₁ + s₂)) → Fin ((h₁ + s₁) + (h₂ + s₂)) :=
  Fin.addCases
    (fun ih ↦ Fin.addCases
      (fun a ↦ Fin.castAdd (h₂ + s₂) (Fin.castAdd s₁ a))
      (fun b ↦ Fin.natAdd (h₁ + s₁) (Fin.castAdd s₂ b)) ih)
    (fun is ↦ Fin.addCases
      (fun a ↦ Fin.castAdd (h₂ + s₂) (Fin.natAdd h₁ a))
      (fun b ↦ Fin.natAdd (h₁ + s₁) (Fin.natAdd h₂ b)) is)

private lemma mixed_split_merge {h₁ s₁ h₂ s₂ : ℕ}
    (v₁ : Fin (h₁ + s₁) → ℝ) (v₂ : Fin (h₂ + s₂) → ℝ) :
    (permuteAffine (splitFirstIdx h₁ s₁ h₂ s₂)).eval
      (mixedHeaviside (h₁ + h₂) (s₁ + s₂)
        ((permuteAffine (mergeFirstIdx h₁ s₁ h₂ s₂)).eval (Fin.append v₁ v₂))) =
      Fin.append (mixedHeaviside h₁ s₁ v₁) (mixedHeaviside h₂ s₂ v₂) := by
  ext i
  rw [eval_permuteAffine]
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · rw [Fin.append_left]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i₁
    · simp only [splitFirstIdx, Fin.addCases_left, mixedHeaviside_castAdd]
      rw [eval_permuteAffine]
      simp [mergeFirstIdx]
    · simp only [splitFirstIdx, Fin.addCases_left, Fin.addCases_right, mixedHeaviside_natAdd]
      rw [eval_permuteAffine]
      simp [mergeFirstIdx]
  · rw [Fin.append_right]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i₂
    · simp only [splitFirstIdx, Fin.addCases_right, Fin.addCases_left, mixedHeaviside_castAdd]
      rw [eval_permuteAffine]
      simp [mergeFirstIdx]
    · simp only [splitFirstIdx, Fin.addCases_right, mixedHeaviside_natAdd]
      rw [eval_permuteAffine]
      simp [mergeFirstIdx]

end AffineBuilders

namespace SkipHeavisideNet

/-- Append `m` pass-through skip wires alongside a `SkipHeavisideNet` without changing its depth
or Heaviside neuron width. -/
def withSkip (m : ℕ) :
    {dIn dOut : ℕ} → SkipHeavisideNet dIn dOut → SkipHeavisideNet (dIn + m) (dOut + m)
  | _, _, affine outLayer => affine (blockAffine outLayer (idAffine m))
  | _, _, cons (hWidth := h) (sWidth := s) layer tail =>
      let reorder : AffineLayer ((h + s) + m) (h + (s + m)) :=
        permuteAffine (Fin.cast (Nat.add_assoc h s m).symm)
      let unorder : AffineLayer (h + (s + m)) ((h + s) + m) :=
        permuteAffine (Fin.cast (Nat.add_assoc h s m))
      cons (hWidth := h) (sWidth := s + m)
        (reorder.comp (blockAffine layer (idAffine m)))
        ((tail.withSkip m).prependAffine unorder)

@[simp]
lemma depth_withSkip (m : ℕ) {dIn dOut : ℕ} (N : SkipHeavisideNet dIn dOut) :
    (N.withSkip m).depth = N.depth := by
  induction N with
  | affine _ => rfl
  | cons _ _ ih => simp [withSkip, ih]

@[simp]
lemma maxWidth_withSkip (m : ℕ) {dIn dOut : ℕ} (N : SkipHeavisideNet dIn dOut) :
    (N.withSkip m).maxWidth = N.maxWidth := by
  induction N with
  | affine _ => rfl
  | cons _ _ ih => simp [withSkip, ih]

@[simp]
lemma eval_withSkip (m : ℕ) {dIn dOut : ℕ} (N : SkipHeavisideNet dIn dOut)
    (x : Fin dIn → ℝ) (w : Fin m → ℝ) :
    (N.withSkip m).eval (Fin.append x w) = Fin.append (N.eval x) w := by
  induction N with
  | affine outLayer =>
    simp [withSkip, eval_blockAffine, eval_idAffine]
  | @cons d' h s d'' layer tail ih =>
    simp only [withSkip, eval_cons, eval_prependAffine, AffineLayer.eval_comp,
      eval_blockAffine, eval_idAffine]
    have hmix :
        (permuteAffine (Fin.cast (Nat.add_assoc h s m))).eval
          (mixedHeaviside h (s + m)
            ((permuteAffine (Fin.cast (Nat.add_assoc h s m).symm)).eval
              (Fin.append (layer.eval x) w))) =
          Fin.append (mixedHeaviside h s (layer.eval x)) w := by
      ext i
      rw [eval_permuteAffine]
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · rw [Fin.append_left]
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i₁
        · have hlt : (Fin.cast (Nat.add_assoc h s m)
              (Fin.castAdd m (Fin.castAdd s a))).val < h := by simp [a.isLt]
          rw [mixedHeaviside_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd hlt hc),
            eval_permuteAffine]
          simp
        · have hnot : ¬ (Fin.cast (Nat.add_assoc h s m)
              (Fin.castAdd m (Fin.natAdd h b))).val < h := by simp
          rw [mixedHeaviside_apply, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot),
            eval_permuteAffine]
          simp
      · have hnot : ¬ (Fin.cast (Nat.add_assoc h s m) (Fin.natAdd (h + s) i₂)).val < h := by
          simp; omega
        rw [mixedHeaviside_apply, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot),
          eval_permuteAffine]
        simp
    rw [hmix, ih]

/-- Parallel composition of two equal-depth `SkipHeavisideNet`s. -/
def parallel₂ : {dIn₁ dOut₁ dIn₂ dOut₂ : ℕ} →
    (N₁ : SkipHeavisideNet dIn₁ dOut₁) → (N₂ : SkipHeavisideNet dIn₂ dOut₂) →
    N₁.depth = N₂.depth → SkipHeavisideNet (dIn₁ + dIn₂) (dOut₁ + dOut₂)
  | _, _, _, _, affine L₁, affine L₂, _ => affine (blockAffine L₁ L₂)
  | _, _, _, _, affine _, cons _ _, h => by simp at h
  | _, _, _, _, cons _ _, affine _, h => by simp at h
  | _, _, _, _, cons (hWidth := h₁) (sWidth := s₁) L₁ tail₁,
      cons (hWidth := h₂) (sWidth := s₂) L₂ tail₂, h =>
      let htail : tail₁.depth = tail₂.depth := by
        rw [depth_cons, depth_cons] at h
        exact Nat.succ.inj h
      cons (hWidth := h₁ + h₂) (sWidth := s₁ + s₂)
        ((permuteAffine (mergeFirstIdx h₁ s₁ h₂ s₂)).comp (blockAffine L₁ L₂))
        ((parallel₂ tail₁ tail₂ htail).prependAffine
          (permuteAffine (splitFirstIdx h₁ s₁ h₂ s₂)))

lemma depth_parallel₂ {dIn₁ dOut₁ dIn₂ dOut₂ : ℕ}
    (N₁ : SkipHeavisideNet dIn₁ dOut₁) (N₂ : SkipHeavisideNet dIn₂ dOut₂)
    (h : N₁.depth = N₂.depth) : (parallel₂ N₁ N₂ h).depth = N₁.depth := by
  induction N₁ generalizing dIn₂ dOut₂ with
  | affine L₁ =>
    cases N₂ with
    | affine L₂ => rfl
    | cons _ _ => simp at h
  | cons L₁ tail₁ ih =>
    cases N₂ with
    | affine _ => simp at h
    | cons L₂ tail₂ =>
      simp only [parallel₂, depth_cons, depth_prependAffine]
      rw [ih tail₂ (by rw [depth_cons, depth_cons] at h; exact Nat.succ.inj h)]

lemma maxWidth_parallel₂_le {dIn₁ dOut₁ dIn₂ dOut₂ : ℕ}
    (N₁ : SkipHeavisideNet dIn₁ dOut₁) (N₂ : SkipHeavisideNet dIn₂ dOut₂)
    (h : N₁.depth = N₂.depth) : (parallel₂ N₁ N₂ h).maxWidth ≤ N₁.maxWidth + N₂.maxWidth := by
  induction N₁ generalizing dIn₂ dOut₂ with
  | affine L₁ =>
    cases N₂ with
    | affine L₂ => simp [parallel₂]
    | cons _ _ => simp at h
  | @cons d₁ h₁ s₁ d₁' L₁ tail₁ ih =>
    cases N₂ with
    | affine _ => simp at h
    | cons L₂ tail₂ =>
      simp only [parallel₂, maxWidth_cons, maxWidth_prependAffine]
      have iht := ih tail₂ (by rw [depth_cons, depth_cons] at h; exact Nat.succ.inj h)
      omega

@[simp]
lemma eval_parallel₂ {dIn₁ dOut₁ dIn₂ dOut₂ : ℕ}
    (N₁ : SkipHeavisideNet dIn₁ dOut₁) (N₂ : SkipHeavisideNet dIn₂ dOut₂)
    (h : N₁.depth = N₂.depth) (x₁ : Fin dIn₁ → ℝ) (x₂ : Fin dIn₂ → ℝ) :
    (parallel₂ N₁ N₂ h).eval (Fin.append x₁ x₂) = Fin.append (N₁.eval x₁) (N₂.eval x₂) := by
  induction N₁ generalizing dIn₂ dOut₂ with
  | affine L₁ =>
    cases N₂ with
    | affine L₂ => simp [parallel₂, eval_blockAffine]
    | cons _ _ => simp at h
  | @cons d₁ h₁ s₁ d₁' L₁ tail₁ ih =>
    cases N₂ with
    | affine _ => simp at h
    | cons L₂ tail₂ =>
      simp only [parallel₂, eval_cons, eval_prependAffine, AffineLayer.eval_comp,
        eval_blockAffine]
      rw [mixed_split_merge]
      exact ih tail₂ (by rw [depth_cons, depth_cons] at h; exact Nat.succ.inj h) _ _

end SkipHeavisideNet

/-- Specification of a bit-quantized weight codebook of at most `2^w` levels per parameter. -/
structure QuantizedParams (w W : ℕ) where
  /-- Codebook mapping `w`-bit vectors to real parameter values. -/
  levels : (Fin w → Bool) → ℝ

/-- Set of functions realized by evaluating `realize` over all `W`-tuples of `w`-bit quantized
weights from `Q`. -/
def quantizedRealizeSet {α : Type*} {w W : ℕ} (Q : QuantizedParams w W)
    (realize : (Fin W → ℝ) → α) : Set α :=
  Set.range fun θ : Fin W → (Fin w → Bool) ↦ realize (fun i ↦ Q.levels (θ i))

lemma quantizedRealizeSet_finite {α : Type*} {w W : ℕ} (Q : QuantizedParams w W)
    (realize : (Fin W → ℝ) → α) : (quantizedRealizeSet Q realize).Finite :=
  Set.finite_range _

/-- A fixed architecture with `W` parameters each quantized to `w` bits realizes at most
`2 ^ (w * W)` distinct functions (`thm:network_gap`). -/
theorem ncard_quantizedRealizeSet_le {α : Type*} {w W : ℕ} (Q : QuantizedParams w W)
    (realize : (Fin W → ℝ) → α) :
    (quantizedRealizeSet Q realize).ncard ≤ 2 ^ (w * W) := by
  classical
  have hcard : Fintype.card (Fin W → (Fin w → Bool)) = 2 ^ (w * W) := by
    simp [← pow_mul]
  calc (quantizedRealizeSet Q realize).ncard
      ≤ (Set.univ : Set (Fin W → (Fin w → Bool))).ncard := by
        rw [quantizedRealizeSet, ← Set.image_univ]
        exact Set.ncard_image_le (Set.toFinite _)
    _ = 2 ^ (w * W) := by simp [hcard]

/-- Set of functions realized by evaluating `realize` over parameter vectors taking values in a
finite codebook `C : Set ℝ`. -/
def quantizedCodebookSet {α : Type*} (W : ℕ) (C : Set ℝ) (realize : (Fin W → ℝ) → α) : Set α :=
  { f | ∃ θ : Fin W → ℝ, (∀ i, θ i ∈ C) ∧ f = realize θ }

/-- A fixed `W`-parameter architecture with every parameter drawn from a codebook `C` of size at
most `2^w` realizes at most `2 ^ (w * W)` distinct functions. -/
theorem ncard_quantizedCodebookSet_le {α : Type*} {w W : ℕ} {C : Set ℝ}
    (hfin : C.Finite) (hC : C.ncard ≤ 2 ^ w) (realize : (Fin W → ℝ) → α) :
    (quantizedCodebookSet W C realize).ncard ≤ 2 ^ (w * W) := by
  classical
  let _instFC : Fintype C := hfin.fintype
  let lift : (Fin W → C) → α := fun θ ↦ realize (fun i ↦ (θ i).1)
  have hsub : quantizedCodebookSet W C realize ⊆ Set.range lift := by
    rintro f ⟨θ, hθ, rfl⟩
    exact ⟨fun i ↦ ⟨θ i, hθ i⟩, rfl⟩
  have hfinR : (Set.range lift).Finite := Set.finite_range _
  have hcardC : Fintype.card C ≤ 2 ^ w := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  calc (quantizedCodebookSet W C realize).ncard
      ≤ (Set.range lift).ncard := Set.ncard_le_ncard hsub hfinR
    _ ≤ (Set.univ : Set (Fin W → C)).ncard := by
        rw [← Set.image_univ]
        exact Set.ncard_image_le (Set.toFinite _)
    _ = (Fintype.card C) ^ W := by simp
    _ ≤ (2 ^ w) ^ W := Nat.pow_le_pow_left hcardC W
    _ = 2 ^ (w * W) := by rw [← pow_mul]

/-! ### 2. Recursive Step Approximation `\Psi_K` to `|x|` and Width-4 Realization -/

/-- Odd threshold nonlinearity
`\sigma_1(x) = -\chi_{(-\infty, -1/2)}(x) + \chi_{[1/2, \infty)}(x)`. -/
noncomputable def sigma1 (x : ℝ) : ℝ :=
  -(if x < -(1 / 2 : ℝ) then 1 else 0) + (if (1 / 2 : ℝ) ≤ x then 1 else 0)

lemma sigma1_def (x : ℝ) :
    sigma1 x = -(if x < -(1 / 2 : ℝ) then 1 else 0) + (if (1 / 2 : ℝ) ≤ x then 1 else 0) := by
  rw [sigma1]

lemma sigma1_eq_heaviside (x : ℝ) :
    sigma1 x = heaviside (x + 1 / 2) + heaviside (x - 1 / 2) - 1 := by
  rw [sigma1_def, heaviside_def, heaviside_def]
  split_ifs <;> linarith

/-- Even threshold nonlinearity
`\sigma_2(x) = \chi_{(-\infty, -1/2)}(x) + \chi_{[1/2, \infty)}(x)`. -/
noncomputable def sigma2 (x : ℝ) : ℝ :=
  (if x < -(1 / 2 : ℝ) then 1 else 0) + (if (1 / 2 : ℝ) ≤ x then 1 else 0)

lemma sigma2_def (x : ℝ) :
    sigma2 x = (if x < -(1 / 2 : ℝ) then 1 else 0) + (if (1 / 2 : ℝ) ≤ x then 1 else 0) := by
  rw [sigma2]

lemma sigma2_eq_heaviside (x : ℝ) :
    sigma2 x = 1 - heaviside (x + 1 / 2) + heaviside (x - 1 / 2) := by
  rw [sigma2_def, heaviside_def, heaviside_def]
  split_ifs <;> linarith

lemma sigma2_nonneg (x : ℝ) : 0 ≤ sigma2 x := by
  rw [sigma2_def]
  split_ifs <;> norm_num

lemma sigma2_le_one (x : ℝ) : sigma2 x ≤ 1 := by
  rw [sigma2_def]
  split_ifs <;> linarith

lemma sigma1_eq_sigma2_of_nonneg {x : ℝ} (hx : 0 ≤ x) : sigma1 x = sigma2 x := by
  rw [sigma1_def, sigma2_def]
  split_ifs <;> linarith

lemma sigma1_eq_neg_sigma2_of_nonpos {x : ℝ} (hx : x ≤ 0) : sigma1 x = -sigma2 x := by
  rw [sigma1_def, sigma2_def]
  split_ifs <;> linarith

/-- Recursive odd sawtooth function `\varphi_k` (`\varphi_0(x) = x`,
`\varphi_{k+1}(x) = 2 \varphi_k(x) - \sigma_1(\varphi_k(x))`). -/
noncomputable def oddSawtooth : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => 2 * oddSawtooth k x - sigma1 (oddSawtooth k x)

@[simp, grind =]
lemma oddSawtooth_zero (x : ℝ) : oddSawtooth 0 x = x := by
  rw [oddSawtooth]

@[simp, grind =]
lemma oddSawtooth_succ (k : ℕ) (x : ℝ) :
    oddSawtooth (k + 1) x = 2 * oddSawtooth k x - sigma1 (oddSawtooth k x) := by
  rw [oddSawtooth]

lemma oddSawtooth_mem_Icc_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    oddSawtooth k x ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [oddSawtooth_succ, sigma1_def]
    split_ifs with h1 h2 <;> constructor <;> linarith [ih.1, ih.2]

lemma oddSawtooth_mem_Icc_nonpos {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) (k : ℕ) :
    oddSawtooth k x ∈ Set.Icc (-1 : ℝ) 0 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [oddSawtooth_succ, sigma1_def]
    split_ifs with h1 h2 <;> constructor <;> linarith [ih.1, ih.2]

/-- Symmetric dyadic indicator `\psi_k(x) = \sigma_2(\varphi_k(x))`. -/
noncomputable def psiSym (k : ℕ) (x : ℝ) : ℝ :=
  sigma2 (oddSawtooth k x)

lemma psiSym_def (k : ℕ) (x : ℝ) : psiSym k x = sigma2 (oddSawtooth k x) := by
  rw [psiSym]

lemma psiSym_nonneg (k : ℕ) (x : ℝ) : 0 ≤ psiSym k x :=
  sigma2_nonneg _

/-- Step-function approximation `\Psi_K(x) = \sum_{l=0}^{K-1} 2^{-l-1} \psi_l(x)` to `|x|`
on `[-1, 1]`. -/
noncomputable def psiApprox (K : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range K, (2 : ℝ) ^ (-((l : ℤ) + 1)) * psiSym l x

lemma psiApprox_def (K : ℕ) (x : ℝ) :
    psiApprox K x = ∑ l ∈ Finset.range K, (2 : ℝ) ^ (-((l : ℤ) + 1)) * psiSym l x := by
  rw [psiApprox]

@[simp]
lemma psiApprox_zero (x : ℝ) : psiApprox 0 x = 0 := by
  simp [psiApprox_def]

lemma psiApprox_succ (K : ℕ) (x : ℝ) :
    psiApprox (K + 1) x = psiApprox K x + (2 : ℝ) ^ (-((K : ℤ) + 1)) * psiSym K x := by
  simp [psiApprox_def, Finset.sum_range_succ]

lemma psiApprox_nonneg (K : ℕ) (x : ℝ) : 0 ≤ psiApprox K x := by
  rw [psiApprox_def]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (by positivity) (psiSym_nonneg l x)

private lemma two_zpow_neg_succ_mul_two (k : ℕ) :
    (2 : ℝ) ^ (-((k : ℤ) + 1)) * 2 = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [show -((k : ℤ) + 1) = -(k : ℤ) + (-1 : ℤ) by ring, zpow_add₀ (by norm_num)]
  norm_num
  ring

lemma psiApprox_eq_of_nonneg (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    psiApprox K x = x - (2 : ℝ) ^ (-(K : ℤ)) * oddSawtooth K x := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hK := oddSawtooth_mem_Icc_nonneg hx K
    have hsig : psiSym K x = 2 * oddSawtooth K x - oddSawtooth (K + 1) x := by
      rw [psiSym_def, ← sigma1_eq_sigma2_of_nonneg hK.1, oddSawtooth_succ]
      ring
    rw [psiApprox_succ, ih, hsig, mul_sub, ← mul_assoc, two_zpow_neg_succ_mul_two]
    push_cast
    ring

lemma psiApprox_eq_of_nonpos (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    psiApprox K x = -x + (2 : ℝ) ^ (-(K : ℤ)) * oddSawtooth K x := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hK := oddSawtooth_mem_Icc_nonpos hx K
    have hsig : psiSym K x = -2 * oddSawtooth K x + oddSawtooth (K + 1) x := by
      rw [psiSym_def]
      have h1 := sigma1_eq_neg_sigma2_of_nonpos hK.2
      rw [oddSawtooth_succ]
      linarith
    rw [psiApprox_succ, ih, hsig]
    have hm : (2 : ℝ) ^ (-((K : ℤ) + 1)) * (-2 * oddSawtooth K x + oddSawtooth (K + 1) x) =
        -((2 : ℝ) ^ (-(K : ℤ)) * oddSawtooth K x) +
          (2 : ℝ) ^ (-((K : ℤ) + 1)) * oddSawtooth (K + 1) x := by
      calc (2 : ℝ) ^ (-((K : ℤ) + 1)) * (-2 * oddSawtooth K x + oddSawtooth (K + 1) x)
          = -(((2 : ℝ) ^ (-((K : ℤ) + 1)) * 2) * oddSawtooth K x) +
              (2 : ℝ) ^ (-((K : ℤ) + 1)) * oddSawtooth (K + 1) x := by ring
        _ = -((2 : ℝ) ^ (-(K : ℤ)) * oddSawtooth K x) +
              (2 : ℝ) ^ (-((K : ℤ) + 1)) * oddSawtooth (K + 1) x := by
            rw [two_zpow_neg_succ_mul_two]
    rw [hm]
    push_cast
    ring

/-- Uniform approximation bounds `0 ≤ |x| - \Psi_K(x) ≤ 2^{-K}` for all `x ∈ [-1, 1]`. -/
theorem abs_sub_psiApprox_bounds (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ |x| - psiApprox K x ∧ |x| - psiApprox K x ≤ (2 : ℝ) ^ (-(K : ℤ)) := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (-(K : ℤ)) := by positivity
  rcases le_total 0 x with hx0 | hx0
  · have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx.2⟩
    have hK := oddSawtooth_mem_Icc_nonneg hxIcc K
    rw [abs_of_nonneg hx0, psiApprox_eq_of_nonneg K hxIcc, sub_sub_cancel]
    exact ⟨mul_nonneg hpow hK.1, mul_le_of_le_one_right hpow hK.2⟩
  · have hxIcc : x ∈ Set.Icc (-1 : ℝ) 0 := ⟨hx.1, hx0⟩
    have hK := oddSawtooth_mem_Icc_nonpos hxIcc K
    rw [abs_of_nonpos hx0, psiApprox_eq_of_nonpos K hxIcc]
    have hdiff : -x - (-x + (2 : ℝ) ^ (-(K : ℤ)) * oddSawtooth K x) =
        (2 : ℝ) ^ (-(K : ℤ)) * (-oddSawtooth K x) := by ring
    rw [hdiff]
    exact ⟨mul_nonneg hpow (by linarith [hK.2]), mul_le_of_le_one_right hpow (by linarith [hK.1])⟩

lemma abs_sub_psiApprox_le (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(|x| - psiApprox K x)| ≤ (2 : ℝ) ^ (-(K : ℤ)) := by
  have hb := abs_sub_psiApprox_bounds K hx
  rw [abs_of_nonneg hb.1]
  exact hb.2

lemma psiApprox_mem_Icc_half (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    psiApprox K x ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hx1 : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hb := (abs_sub_psiApprox_bounds K hx1).1
  have habs : |x| ≤ 1 / 2 := abs_le.mpr hx
  exact ⟨psiApprox_nonneg K x, by linarith⟩

private noncomputable def absInitLayer : AffineLayer 1 (4 + 2) where
  weight := Matrix.of fun i _ ↦ if i.val < 5 then (1 : ℝ) else 0
  bias := fun i ↦
    if i = (0 : Fin (4 + 2)) ∨ i = 2 then (1 / 2 : ℝ)
    else if i = 1 ∨ i = 3 then -(1 / 2 : ℝ)
    else 0

private noncomputable def absStepLayer (l : ℕ) : AffineLayer (4 + 2) (4 + 2) where
  weight := Matrix.of fun i j ↦
    if i.val < 5 then
      if j = (0 : Fin (4 + 2)) ∨ j = 1 then (-1 : ℝ)
      else if j = 4 then 2
      else 0
    else
      if j = 2 then -((2 : ℝ) ^ (-((l : ℤ) + 1)))
      else if j = 3 then (2 : ℝ) ^ (-((l : ℤ) + 1))
      else if j = 5 then 1
      else 0
  bias := fun i ↦
    if i.val < 5 then
      1 + (if i = (0 : Fin (4 + 2)) ∨ i = 2 then (1 / 2 : ℝ)
        else if i = 1 ∨ i = 3 then -(1 / 2 : ℝ) else 0)
    else (2 : ℝ) ^ (-((l : ℤ) + 1))

private noncomputable def absOutLayer (l : ℕ) : AffineLayer (4 + 2) 1 where
  weight := Matrix.of fun _ j ↦
    if j = (2 : Fin (4 + 2)) then -((2 : ℝ) ^ (-((l : ℤ) + 1)))
    else if j = 3 then (2 : ℝ) ^ (-((l : ℤ) + 1))
    else if j = 5 then 1
    else 0
  bias := fun _ ↦ (2 : ℝ) ^ (-((l : ℤ) + 1))

private noncomputable def absTailNet (l : ℕ) : ℕ → SkipHeavisideNet (4 + 2) 1
  | 0 => SkipHeavisideNet.affine (absOutLayer l)
  | r + 1 =>
      SkipHeavisideNet.cons (hWidth := 4) (sWidth := 2) (absStepLayer l)
        (absTailNet (l + 1) r)

/-- Width-`4`, depth-`K` skip-connected Heaviside network realizing `\Psi_K` (`fig:abs_approx`). -/
noncomputable def absHeavisideNet : ℕ → SkipHeavisideNet 1 1
  | 0 => SkipHeavisideNet.affine ⟨0, 0⟩
  | m + 1 => SkipHeavisideNet.cons (hWidth := 4) (sWidth := 2) absInitLayer (absTailNet 0 m)

private lemma depth_absTailNet (l rem : ℕ) : (absTailNet l rem).depth = rem := by
  induction rem generalizing l with
  | zero => rfl
  | succ r ih => simp [absTailNet, ih]

@[simp]
lemma depth_absHeavisideNet (K : ℕ) : (absHeavisideNet K).depth = K := by
  cases K with
  | zero => rfl
  | succ m => simp [absHeavisideNet, depth_absTailNet]

private lemma maxWidth_absTailNet_le (l rem : ℕ) : (absTailNet l rem).maxWidth ≤ 4 := by
  induction rem generalizing l with
  | zero => simp [absTailNet]
  | succ r ih =>
    simp only [absTailNet, SkipHeavisideNet.maxWidth_cons]
    exact max_le le_rfl (ih (l + 1))

lemma maxWidth_absHeavisideNet_le (K : ℕ) : (absHeavisideNet K).maxWidth ≤ 4 := by
  cases K with
  | zero => simp [absHeavisideNet]
  | succ m =>
    simp only [absHeavisideNet, SkipHeavisideNet.maxWidth_cons]
    exact max_le le_rfl (maxWidth_absTailNet_le 0 m)

lemma maxWidth_absHeavisideNet_of_pos {K : ℕ} (hK : 0 < K) :
    (absHeavisideNet K).maxWidth = 4 := by
  cases K with
  | zero => omega
  | succ m =>
    simp only [absHeavisideNet, SkipHeavisideNet.maxWidth_cons]
    exact max_eq_left (maxWidth_absTailNet_le 0 m)

private noncomputable def absState (l : ℕ) (x : ℝ) : Fin (4 + 2) → ℝ :=
  ![heaviside (oddSawtooth l x + 1 / 2), heaviside (oddSawtooth l x - 1 / 2),
    heaviside (oddSawtooth l x + 1 / 2), heaviside (oddSawtooth l x - 1 / 2),
    oddSawtooth l x, psiApprox l x]

private lemma mixed_absInitLayer (x : Fin 1 → ℝ) :
    mixedHeaviside 4 2 (absInitLayer.eval x) = absState 0 (x 0) := by
  ext i
  fin_cases i <;>
    simp [absInitLayer, mixedHeaviside_apply, absState, Matrix.mulVec, dotProduct,
      sub_eq_add_neg]

private lemma mixed_absStepLayer (l : ℕ) (x : ℝ) :
    mixedHeaviside 4 2 ((absStepLayer l).eval (absState l x)) = absState (l + 1) x := by
  ext i
  fin_cases i <;>
    simp [-neg_add_rev, mixedHeaviside_apply, absStepLayer, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, absState, sigma1_eq_heaviside, psiApprox_succ, psiSym_def,
      sigma2_eq_heaviside]
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring
  · ring
  · ring

private lemma eval_absOutLayer (l : ℕ) (x : ℝ) :
    (absOutLayer l).eval (absState l x) 0 = psiApprox (l + 1) x := by
  rw [psiApprox_succ, psiSym_def, sigma2_eq_heaviside]
  simp [-neg_add_rev, absOutLayer, Matrix.mulVec, dotProduct, Fin.sum_univ_six, absState]
  ring

private lemma eval_absTailNet (l rem : ℕ) (x : ℝ) :
    (absTailNet l rem).eval (absState l x) 0 = psiApprox (l + rem + 1) x := by
  induction rem generalizing l with
  | zero =>
    rw [absTailNet, SkipHeavisideNet.eval_affine, eval_absOutLayer, add_zero]
  | succ r ih =>
    simp only [absTailNet, SkipHeavisideNet.eval_cons]
    rw [mixed_absStepLayer, ih (l + 1), show l + 1 + r + 1 = l + (r + 1) + 1 by omega]

/-- `absHeavisideNet K` realizes `\Psi_K` exactly on `ℝ`. -/
@[simp]
theorem eval_absHeavisideNet (K : ℕ) (x : Fin 1 → ℝ) :
    (absHeavisideNet K).eval x 0 = psiApprox K (x 0) := by
  cases K with
  | zero => simp [absHeavisideNet, Matrix.mulVec]
  | succ m =>
    simp only [absHeavisideNet, SkipHeavisideNet.eval_cons]
    rw [mixed_absInitLayer, eval_absTailNet 0 m (x 0), zero_add]

/-! ### 3. Triangle-Wave Iteration, Squaring, and Pointwise Product (`thm:product`) -/

/-- Symmetric tent map `\delta(x) = 1 - 2 |x - 1/2|`. -/
noncomputable def tentHat (x : ℝ) : ℝ :=
  1 - 2 * |x - 1 / 2|

lemma tentHat_def (x : ℝ) : tentHat x = 1 - 2 * |x - 1 / 2| := by
  rw [tentHat]

lemma tentHat_eq_tentMap {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    tentHat x = tentMap x := by
  rw [tentHat_def, tentMap_def, relu_def, relu_def, relu_def]
  rcases le_total x (1 / 2 : ℝ) with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_left hx.1, max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), max_eq_left hx.1, max_eq_left (by linarith),
      max_eq_right (by linarith [hx.2])]
    ring

lemma abs_tentHat_sub_le (u v : ℝ) : |tentHat u - tentHat v| ≤ 2 * |u - v| := by
  rw [tentHat_def, tentHat_def,
    show (1 - 2 * |u - 1 / 2|) - (1 - 2 * |v - 1 / 2|) = 2 * (|v - 1 / 2| - |u - 1 / 2|) by ring,
    abs_mul, abs_of_pos (by norm_num)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simpa [sub_sub_sub_cancel_right, abs_sub_comm] using abs_abs_sub_abs_le (v - 1 / 2) (u - 1 / 2)

/-- Heaviside approximation `\hat{\delta}_K(x) = 1 - 2 \Psi_K(x - 1/2)` to `\delta` on `[0, 1]`. -/
noncomputable def hatDelta (K : ℕ) (x : ℝ) : ℝ :=
  1 - 2 * psiApprox K (x - 1 / 2)

lemma hatDelta_def (K : ℕ) (x : ℝ) : hatDelta K x = 1 - 2 * psiApprox K (x - 1 / 2) := by
  rw [hatDelta]

lemma hatDelta_mem_Icc (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    hatDelta K x ∈ Set.Icc (0 : ℝ) 1 := by
  have hy : x - 1 / 2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hp := psiApprox_mem_Icc_half K hy
  rw [hatDelta_def]
  exact ⟨by linarith [hp.2], by linarith [hp.1]⟩

/-- `T`-fold iterate `\hat{\delta}_{K, T}` of `\hat{\delta}_K`. -/
noncomputable def hatDeltaIter (K T : ℕ) (x : ℝ) : ℝ :=
  (hatDelta K)^[T] x

@[simp]
lemma hatDeltaIter_zero (K : ℕ) (x : ℝ) : hatDeltaIter K 0 x = x := by
  rw [hatDeltaIter, Function.iterate_zero, id_eq]

lemma hatDeltaIter_succ (K T : ℕ) (x : ℝ) :
    hatDeltaIter K (T + 1) x = hatDelta K (hatDeltaIter K T x) := by
  rw [hatDeltaIter, Function.iterate_succ_apply']
  rfl

lemma hatDeltaIter_mem_Icc (K T : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    hatDeltaIter K T x ∈ Set.Icc (0 : ℝ) 1 := by
  induction T with
  | zero => simpa using hx
  | succ T ih =>
    rw [hatDeltaIter_succ]
    exact hatDelta_mem_Icc K ih

lemma abs_tentHat_sub_hatDelta_le (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |tentHat x - hatDelta K x| ≤ 2 * (2 : ℝ) ^ (-(K : ℤ)) := by
  have hy : x - 1 / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [tentHat_def, hatDelta_def,
    show (1 - 2 * |x - 1 / 2|) - (1 - 2 * psiApprox K (x - 1 / 2)) =
      2 * (psiApprox K (x - 1 / 2) - |x - 1 / 2|) by ring,
    abs_mul, abs_of_pos (by norm_num), abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (abs_sub_psiApprox_le K hy) (by norm_num)

/-- Error propagation across `T` compositions of `\hat{\delta}_K`:
`|\delta_T(x) - \hat{\delta}_{K,T}(x)| \le (2^T - 1) \cdot 2^{1-K}` on `[0, 1]`. -/
theorem abs_sawtooth_sub_hatDeltaIter_le (K T : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |sawtooth T x - hatDeltaIter K T x| ≤ ((2 : ℝ) ^ T - 1) * (2 * (2 : ℝ) ^ (-(K : ℤ))) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hS : sawtooth T x ∈ Set.Icc (0 : ℝ) 1 := sawtooth_mem_Icc T hx
    have hH : hatDeltaIter K T x ∈ Set.Icc (0 : ℝ) 1 := hatDeltaIter_mem_Icc K T hx
    rw [sawtooth_succ, ← tentHat_eq_tentMap hS, hatDeltaIter_succ]
    calc |tentHat (sawtooth T x) - hatDelta K (hatDeltaIter K T x)|
        ≤ |tentHat (sawtooth T x) - tentHat (hatDeltaIter K T x)| +
            |tentHat (hatDeltaIter K T x) - hatDelta K (hatDeltaIter K T x)| := abs_sub_le _ _ _
      _ ≤ 2 * |sawtooth T x - hatDeltaIter K T x| + 2 * (2 : ℝ) ^ (-(K : ℤ)) :=
          add_le_add (abs_tentHat_sub_le _ _) (abs_tentHat_sub_hatDelta_le K hH)
      _ ≤ 2 * (((2 : ℝ) ^ T - 1) * (2 * (2 : ℝ) ^ (-(K : ℤ)))) +
            2 * (2 : ℝ) ^ (-(K : ℤ)) := by
          gcongr
      _ = ((2 : ℝ) ^ (T + 1) - 1) * (2 * (2 : ℝ) ^ (-(K : ℤ))) := by ring

/-- Yarotsky Heaviside square approximation
`x - \sum_{t=0}^{S-1} 4^{-t-1} \hat{\delta}_{K, t+1}(x)`. -/
noncomputable def sqApprox (S K : ℕ) (x : ℝ) : ℝ :=
  x - ∑ t ∈ Finset.range S, (4⁻¹ : ℝ) ^ (t + 1) * hatDeltaIter K (t + 1) x

lemma sqApprox_def (S K : ℕ) (x : ℝ) :
    sqApprox S K x = x - ∑ t ∈ Finset.range S, (4⁻¹ : ℝ) ^ (t + 1) * hatDeltaIter K (t + 1) x := by
  rw [sqApprox]

@[simp]
lemma sqApprox_zero (K : ℕ) (x : ℝ) : sqApprox 0 K x = x := by
  simp [sqApprox_def]

lemma sqApprox_succ (S K : ℕ) (x : ℝ) :
    sqApprox (S + 1) K x = sqApprox S K x - (4⁻¹ : ℝ) ^ (S + 1) * hatDeltaIter K (S + 1) x := by
  simp [sqApprox_def, Finset.sum_range_succ]
  ring

private lemma sum_half_pow_le_one (S : ℕ) :
    ∑ t ∈ Finset.range S, (2⁻¹ : ℝ) ^ (t + 1) ≤ 1 := by
  induction S with
  | zero => simp
  | succ S ih =>
    have hsum : ∑ t ∈ Finset.range (S + 1), (2⁻¹ : ℝ) ^ (t + 1) = 1 - (2⁻¹ : ℝ) ^ (S + 1) := by
      clear ih
      induction S with
      | zero => norm_num
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk, pow_succ]
        ring
    rw [hsum]
    have hnonneg : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (S + 1) := by positivity
    linarith

lemma abs_sqApprox_sub_sq_le (S : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |sqApprox S (2 * S) x - x ^ 2| ≤ (9 / 4 : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by
  set ysum : ℝ := x - ∑ t ∈ Finset.range S, (4⁻¹ : ℝ) ^ (t + 1) * sawtooth (t + 1) x
  have hyar : |ysum - x ^ 2| ≤ (4⁻¹ : ℝ) ^ (S + 1) := by
    rw [show ysum - x ^ 2 = (4⁻¹ : ℝ) ^ S * (sawtooth S x - (sawtooth S x) ^ 2) by
      exact yarotsky_sum_sub_sq S hx]
    have hs := sawtooth_mem_Icc S hx
    have h0 : 0 ≤ sawtooth S x - (sawtooth S x) ^ 2 := by nlinarith [hs.1, hs.2]
    have hle : sawtooth S x - (sawtooth S x) ^ 2 ≤ 4⁻¹ := by
      nlinarith [sq_nonneg (sawtooth S x - 2⁻¹)]
    have hpow : (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ S := by positivity
    rw [abs_of_nonneg (mul_nonneg hpow h0), pow_succ]
    exact mul_le_mul_of_nonneg_left hle hpow
  have hdiff : |sqApprox S (2 * S) x - ysum| ≤ 2 * (2 : ℝ) ^ (-((2 * S : ℕ) : ℤ)) := by
    have hrew : sqApprox S (2 * S) x - ysum =
        ∑ t ∈ Finset.range S,
          (4⁻¹ : ℝ) ^ (t + 1) * (sawtooth (t + 1) x - hatDeltaIter (2 * S) (t + 1) x) := by
      simp only [sqApprox_def, ysum, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hrew]
    calc |∑ t ∈ Finset.range S,
            (4⁻¹ : ℝ) ^ (t + 1) * (sawtooth (t + 1) x - hatDeltaIter (2 * S) (t + 1) x)|
        ≤ ∑ t ∈ Finset.range S,
            |(4⁻¹ : ℝ) ^ (t + 1) * (sawtooth (t + 1) x - hatDeltaIter (2 * S) (t + 1) x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range S,
            (2⁻¹ : ℝ) ^ (t + 1) * (2 * (2 : ℝ) ^ (-((2 * S : ℕ) : ℤ))) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have herr := abs_sawtooth_sub_hatDeltaIter_le (2 * S) (t + 1) hx
          have h4 : (4⁻¹ : ℝ) ^ (t + 1) * ((2 : ℝ) ^ (t + 1) - 1) ≤ (2⁻¹ : ℝ) ^ (t + 1) := by
            have hpow4 : (4⁻¹ : ℝ) ^ (t + 1) * (2 : ℝ) ^ (t + 1) = (2⁻¹ : ℝ) ^ (t + 1) := by
              rw [← mul_pow]; norm_num
            have hnonneg : (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ (t + 1) := by positivity
            linarith [hpow4]
          calc (4⁻¹ : ℝ) ^ (t + 1) * |sawtooth (t + 1) x - hatDeltaIter (2 * S) (t + 1) x|
              ≤ (4⁻¹ : ℝ) ^ (t + 1) *
                  (((2 : ℝ) ^ (t + 1) - 1) * (2 * (2 : ℝ) ^ (-((2 * S : ℕ) : ℤ)))) :=
                mul_le_mul_of_nonneg_left herr (by positivity)
            _ = ((4⁻¹ : ℝ) ^ (t + 1) * ((2 : ℝ) ^ (t + 1) - 1)) *
                  (2 * (2 : ℝ) ^ (-((2 * S : ℕ) : ℤ))) := by ring
            _ ≤ (2⁻¹ : ℝ) ^ (t + 1) * (2 * (2 : ℝ) ^ (-((2 * S : ℕ) : ℤ))) :=
                mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (∑ t ∈ Finset.range S, (2⁻¹ : ℝ) ^ (t + 1)) *
            (2 * (2 : ℝ) ^ (-((2 * S : ℕ) : ℤ))) := by rw [← Finset.sum_mul]
      _ ≤ 1 * (2 * (2 : ℝ) ^ (-((2 * S : ℕ) : ℤ))) :=
          mul_le_mul_of_nonneg_right (sum_half_pow_le_one S) (by positivity)
      _ = 2 * (2 : ℝ) ^ (-((2 * S : ℕ) : ℤ)) := one_mul _
  have h2pow : (2 : ℝ) ^ (-((2 * S : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(S : ℤ)) := by
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h4pow : (4⁻¹ : ℝ) ^ (S + 1) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by
    have h4eq : (4⁻¹ : ℝ) ^ S = (2⁻¹ : ℝ) ^ (2 * S) := by
      rw [pow_mul]
      norm_num
    have h2le : (2⁻¹ : ℝ) ^ (2 * S) ≤ (2⁻¹ : ℝ) ^ S :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2eq : (2⁻¹ : ℝ) ^ S = (2 : ℝ) ^ (-(S : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [pow_succ', h4eq]
    calc (4⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ (2 * S)
        ≤ (4⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ S := mul_le_mul_of_nonneg_left h2le (by norm_num)
      _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by rw [h2eq]; norm_num
  calc |sqApprox S (2 * S) x - x ^ 2|
      ≤ |sqApprox S (2 * S) x - ysum| + |ysum - x ^ 2| := abs_sub_le _ _ _
    _ ≤ 2 * (2 : ℝ) ^ (-((2 * S : ℕ) : ℤ)) + (4⁻¹ : ℝ) ^ (S + 1) := add_le_add hdiff hyar
    _ ≤ 2 * (2 : ℝ) ^ (-(S : ℤ)) + (1 / 4 : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) :=
        add_le_add (mul_le_mul_of_nonneg_left h2pow (by norm_num)) h4pow
    _ = (9 / 4 : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by ring

private noncomputable def deltaPreLayer : AffineLayer 2 (1 + 1) where
  weight := 1
  bias := ![-(1 / 2 : ℝ), 0]

private noncomputable def deltaPostLayer (c : ℝ) : AffineLayer (1 + 1) 2 where
  weight := ![![(-2 : ℝ), 0], ![2 * c, 1]]
  bias := ![1, -c]

private noncomputable def deltaStepNet (K : ℕ) (c : ℝ) : SkipHeavisideNet 2 2 :=
  ((SkipHeavisideNet.affine (deltaPostLayer c)).comp ((absHeavisideNet K).withSkip 1)).comp
    (SkipHeavisideNet.affine deltaPreLayer)

private lemma eval_deltaStepNet (K : ℕ) (c y s : ℝ) :
    (deltaStepNet K c).eval ![y, s] = ![hatDelta K y, s - c * hatDelta K y] := by
  have hpre : deltaPreLayer.eval ![y, s] = Fin.append ![y - 1 / 2] ![s] := by
    ext i
    fin_cases i <;>
      simp [deltaPreLayer, Matrix.mulVec, dotProduct, Fin.append, Fin.addCases, sub_eq_add_neg]
  have hmid : ((absHeavisideNet K).withSkip 1).eval (Fin.append ![y - 1 / 2] ![s]) =
      ![psiApprox K (y - 1 / 2), s] := by
    rw [SkipHeavisideNet.eval_withSkip]
    ext i
    fin_cases i <;> simp [Fin.append, Fin.addCases]
  rw [deltaStepNet, SkipHeavisideNet.eval_comp, SkipHeavisideNet.eval_comp,
    SkipHeavisideNet.eval_affine, SkipHeavisideNet.eval_affine, hpre, hmid]
  ext i
  fin_cases i <;>
    simp [deltaPostLayer, Matrix.mulVec, dotProduct, hatDelta_def] <;>
    ring

private noncomputable def sqDupLayer : AffineLayer 1 2 where
  weight := Matrix.of fun _ _ ↦ 1
  bias := 0

private noncomputable def sqProjLayer : AffineLayer 2 1 where
  weight := ![![0, 1]]
  bias := 0

private noncomputable def sqIterNet (K : ℕ) : ℕ → SkipHeavisideNet 1 2
  | 0 => SkipHeavisideNet.affine sqDupLayer
  | t + 1 => (deltaStepNet K ((4⁻¹ : ℝ) ^ (t + 1))).comp (sqIterNet K t)

/-- Width-`4`, depth-`2 S^2` Heaviside network realizing `sqApprox S (2 * S)`. -/
noncomputable def sqApproxHeavisideNet (S : ℕ) : SkipHeavisideNet 1 1 :=
  (SkipHeavisideNet.affine sqProjLayer).comp (sqIterNet (2 * S) S)

private lemma depth_sqIterNet (K t : ℕ) : (sqIterNet K t).depth = t * K := by
  induction t with
  | zero => simp [sqIterNet]
  | succ t ih =>
    simp only [sqIterNet, deltaStepNet, SkipHeavisideNet.depth_comp,
      SkipHeavisideNet.depth_affine, SkipHeavisideNet.depth_withSkip, depth_absHeavisideNet, ih]
    ring

@[simp]
lemma depth_sqApproxHeavisideNet (S : ℕ) : (sqApproxHeavisideNet S).depth = 2 * S ^ 2 := by
  simp only [sqApproxHeavisideNet, SkipHeavisideNet.depth_comp, SkipHeavisideNet.depth_affine,
    depth_sqIterNet]
  ring

private lemma maxWidth_sqIterNet_le (K t : ℕ) : (sqIterNet K t).maxWidth ≤ 4 := by
  induction t with
  | zero => simp [sqIterNet]
  | succ t ih =>
    simp only [sqIterNet, deltaStepNet, SkipHeavisideNet.maxWidth_comp,
      SkipHeavisideNet.maxWidth_affine, SkipHeavisideNet.maxWidth_withSkip, zero_max, max_zero]
    exact max_le (maxWidth_absHeavisideNet_le K) ih

lemma maxWidth_sqApproxHeavisideNet_le (S : ℕ) : (sqApproxHeavisideNet S).maxWidth ≤ 4 := by
  simp only [sqApproxHeavisideNet, SkipHeavisideNet.maxWidth_comp,
    SkipHeavisideNet.maxWidth_affine, zero_max]
  exact maxWidth_sqIterNet_le (2 * S) S

private lemma eval_sqIterNet (K t : ℕ) (x : ℝ) :
    (sqIterNet K t).eval ![x] = ![hatDeltaIter K t x, sqApprox t K x] := by
  induction t with
  | zero =>
    ext i
    fin_cases i <;> simp [sqIterNet, sqDupLayer, Matrix.mulVec, dotProduct]
  | succ t ih =>
    rw [sqIterNet, SkipHeavisideNet.eval_comp, ih, eval_deltaStepNet, ← hatDeltaIter_succ,
      ← sqApprox_succ]

@[simp]
lemma eval_sqApproxHeavisideNet (S : ℕ) (x : Fin 1 → ℝ) :
    (sqApproxHeavisideNet S).eval x 0 = sqApprox S (2 * S) (x 0) := by
  have hx : x = ![x 0] := by
    ext i
    fin_cases i
    rfl
  rw [hx, sqApproxHeavisideNet, SkipHeavisideNet.eval_comp, eval_sqIterNet]
  simp [sqProjLayer, Matrix.mulVec, dotProduct]

private noncomputable def prodPreLayer : AffineLayer 2 (1 + (1 + 1)) where
  weight := ![![(1 / 2 : ℝ), 1 / 2], ![1, 0], ![0, 1]]
  bias := 0

private noncomputable def prodPostLayer : AffineLayer (1 + (1 + 1)) 1 where
  weight := ![![(2 : ℝ), -(1 / 2), -(1 / 2)]]
  bias := 0

/-- Width-`12`, depth-`2 * S^2` skip-connected Heaviside network approximating pointwise
multiplication `(a, b) ↦ a * b` on `[0, 1]^2` (`thm:product`). -/
noncomputable def prodHeavisideNet (S : ℕ) : SkipHeavisideNet 2 1 :=
  let sq := sqApproxHeavisideNet S
  let sq2 := SkipHeavisideNet.parallel₂ sq sq rfl
  let sq3 := SkipHeavisideNet.parallel₂ sq sq2 (SkipHeavisideNet.depth_parallel₂ sq sq rfl).symm
  ((SkipHeavisideNet.affine prodPostLayer).comp sq3).comp
    (SkipHeavisideNet.affine prodPreLayer)

lemma depth_prodHeavisideNet (S : ℕ) : (prodHeavisideNet S).depth = 2 * S ^ 2 := by
  simp only [prodHeavisideNet, SkipHeavisideNet.depth_comp, SkipHeavisideNet.depth_affine]
  rw [SkipHeavisideNet.depth_parallel₂, depth_sqApproxHeavisideNet]
  ring

lemma depth_prodHeavisideNet_le (S : ℕ) : (prodHeavisideNet S).depth ≤ 2 * S ^ 2 + 2 := by
  rw [depth_prodHeavisideNet]
  omega

lemma maxWidth_prodHeavisideNet_le (S : ℕ) : (prodHeavisideNet S).maxWidth ≤ 12 := by
  simp only [prodHeavisideNet, SkipHeavisideNet.maxWidth_comp, SkipHeavisideNet.maxWidth_affine]
  have h1 := maxWidth_sqApproxHeavisideNet_le S
  have h2 := SkipHeavisideNet.maxWidth_parallel₂_le (sqApproxHeavisideNet S)
    (sqApproxHeavisideNet S) rfl
  have h3 := SkipHeavisideNet.maxWidth_parallel₂_le (sqApproxHeavisideNet S)
    (SkipHeavisideNet.parallel₂ (sqApproxHeavisideNet S) (sqApproxHeavisideNet S) rfl)
    (SkipHeavisideNet.depth_parallel₂ _ _ rfl).symm
  omega

@[simp]
lemma eval_prodHeavisideNet (S : ℕ) (a b : ℝ) :
    (prodHeavisideNet S).eval ![a, b] 0 =
      2 * sqApprox S (2 * S) ((a + b) / 2) - (1 / 2) * sqApprox S (2 * S) a -
        (1 / 2) * sqApprox S (2 * S) b := by
  have hpre : prodPreLayer.eval ![a, b] =
      Fin.append ![(a + b) / 2] (Fin.append ![a] ![b]) := by
    ext i
    fin_cases i <;>
      simp [prodPreLayer, Matrix.mulVec, dotProduct, Fin.append, Fin.addCases];
      ring
  rw [prodHeavisideNet, SkipHeavisideNet.eval_comp, SkipHeavisideNet.eval_comp,
    SkipHeavisideNet.eval_affine, SkipHeavisideNet.eval_affine, hpre,
    SkipHeavisideNet.eval_parallel₂, SkipHeavisideNet.eval_parallel₂]
  simp [prodPostLayer, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.append, Fin.addCases]
  ring

/-- Uniform approximation bound for `prodHeavisideNet S` on `[0, 1]^2` for all `S : ℕ`. -/
theorem abs_mul_sub_prodHeavisideNet_le_base (S : ℕ) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a * b - (prodHeavisideNet S).eval ![a, b] 0| ≤ 7 * (2 : ℝ) ^ (-(S : ℤ)) := by
  have hm : (a + b) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have he1 := abs_sqApprox_sub_sq_le S hm
  have he2 := abs_sqApprox_sub_sq_le S ha
  have he3 := abs_sqApprox_sub_sq_le S hb
  have hpol : a * b - (prodHeavisideNet S).eval ![a, b] 0 =
      2 * (((a + b) / 2) ^ 2 - sqApprox S (2 * S) ((a + b) / 2)) -
        (1 / 2) * (a ^ 2 - sqApprox S (2 * S) a) -
        (1 / 2) * (b ^ 2 - sqApprox S (2 * S) b) := by
    rw [eval_prodHeavisideNet]
    ring
  rw [hpol]
  set e1 : ℝ := 2 * (((a + b) / 2) ^ 2 - sqApprox S (2 * S) ((a + b) / 2))
  set e2 : ℝ := (1 / 2) * (a ^ 2 - sqApprox S (2 * S) a)
  set e3 : ℝ := (1 / 2) * (b ^ 2 - sqApprox S (2 * S) b)
  calc |e1 - e2 - e3|
      ≤ |e1 - e2| + |e3| := abs_sub _ _
    _ ≤ |e1| + |e2| + |e3| := add_le_add (abs_sub _ _) le_rfl
    _ = 2 * |sqApprox S (2 * S) ((a + b) / 2) - ((a + b) / 2) ^ 2| +
          (1 / 2) * |sqApprox S (2 * S) a - a ^ 2| +
          (1 / 2) * |sqApprox S (2 * S) b - b ^ 2| := by
        simp only [e1, e2, e3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sub_comm]
    _ ≤ 2 * ((9 / 4 : ℝ) * (2 : ℝ) ^ (-(S : ℤ))) +
          (1 / 2) * ((9 / 4 : ℝ) * (2 : ℝ) ^ (-(S : ℤ))) +
          (1 / 2) * ((9 / 4 : ℝ) * (2 : ℝ) ^ (-(S : ℤ))) := by
        gcongr
    _ ≤ 7 * (2 : ℝ) ^ (-(S : ℤ)) := by
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(S : ℤ)) := by positivity
        linarith

/-- Pointwise multiplication approximation (`thm:product`): for all `0 < S`, `prodHeavisideNet S`
has width `≤ 12`, depth `≤ 2 * S^2 + 2`, and error `≤ 7 * S * 2^(-S)` on `[0, 1]^2`. -/
theorem thm_product {S : ℕ} (hS : 0 < S) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a * b - (prodHeavisideNet S).eval ![a, b] 0| ≤ 7 * (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by
  have h1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(S : ℤ)) := by positivity
  calc |a * b - (prodHeavisideNet S).eval ![a, b] 0|
      ≤ 7 * (2 : ℝ) ^ (-(S : ℤ)) := abs_mul_sub_prodHeavisideNet_le_base S ha hb
    _ ≤ 7 * (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num)

/-- Uniform multiplication approximation for all `S : ℕ`, with `max 1 S` factor. -/
theorem thm_product_all (S : ℕ) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a * b - (prodHeavisideNet S).eval ![a, b] 0| ≤
      7 * max 1 (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(S : ℤ)) := by positivity
  calc |a * b - (prodHeavisideNet S).eval ![a, b] 0|
      ≤ 7 * (2 : ℝ) ^ (-(S : ℤ)) := abs_mul_sub_prodHeavisideNet_le_base S ha hb
    _ ≤ 7 * max 1 (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by
        have hm : (1 : ℝ) ≤ max 1 (S : ℝ) := le_max_left _ _
        nlinarith

private noncomputable def mulScaledPreLayer : AffineLayer 2 (2 + 2) where
  weight := ![![(1 / 2 : ℝ), 0], ![0, 1 / 2], ![1, 0], ![0, 1]]
  bias := ![1 / 2, 1 / 2, 0, 0]

private noncomputable def mulScaledPostLayer : AffineLayer (1 + 2) 1 where
  weight := ![![(4 : ℝ), -1, -1]]
  bias := ![-1]

/-- Rescaled width-`12`, depth-`2 * S^2` Heaviside network approximating `(a, b) ↦ a * b` on
`[-1, 1]^2` for `thm:heaviside_joint`. -/
noncomputable def mulScaledHeavisideNet (S : ℕ) : SkipHeavisideNet 2 1 :=
  ((SkipHeavisideNet.affine mulScaledPostLayer).comp ((prodHeavisideNet S).withSkip 2)).comp
    (SkipHeavisideNet.affine mulScaledPreLayer)

lemma depth_mulScaledHeavisideNet (S : ℕ) : (mulScaledHeavisideNet S).depth = 2 * S ^ 2 := by
  simp [mulScaledHeavisideNet, depth_prodHeavisideNet]

lemma depth_mulScaledHeavisideNet_le (S : ℕ) :
    (mulScaledHeavisideNet S).depth ≤ 2 * S ^ 2 + 2 := by
  rw [depth_mulScaledHeavisideNet]
  omega

lemma maxWidth_mulScaledHeavisideNet_le (S : ℕ) : (mulScaledHeavisideNet S).maxWidth ≤ 12 := by
  simp only [mulScaledHeavisideNet, SkipHeavisideNet.maxWidth_comp,
    SkipHeavisideNet.maxWidth_affine, SkipHeavisideNet.maxWidth_withSkip, zero_max, max_zero]
  exact maxWidth_prodHeavisideNet_le S

@[simp]
lemma eval_mulScaledHeavisideNet (S : ℕ) (a b : ℝ) :
    (mulScaledHeavisideNet S).eval ![a, b] 0 =
      4 * (prodHeavisideNet S).eval ![(a + 1) / 2, (b + 1) / 2] 0 - a - b - 1 := by
  have hpre : mulScaledPreLayer.eval ![a, b] =
      Fin.append ![(a + 1) / 2, (b + 1) / 2] ![a, b] := by
    ext i
    fin_cases i <;>
      simp [mulScaledPreLayer, Matrix.mulVec, dotProduct, Fin.append, Fin.addCases] <;>
      ring
  rw [mulScaledHeavisideNet, SkipHeavisideNet.eval_comp, SkipHeavisideNet.eval_comp,
    SkipHeavisideNet.eval_affine, SkipHeavisideNet.eval_affine, hpre,
    SkipHeavisideNet.eval_withSkip]
  simp [mulScaledPostLayer, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.append,
    Fin.addCases]
  ring

/-- Uniform error bound for `mulScaledHeavisideNet S` on `[-1, 1]^2` for all `S : ℕ`. -/
theorem abs_mul_sub_mulScaledHeavisideNet_le_base (S : ℕ) {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    |a * b - (mulScaledHeavisideNet S).eval ![a, b] 0| ≤ 28 * (2 : ℝ) ^ (-(S : ℤ)) := by
  have hu : (a + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hv : (b + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hpol : a * b - (mulScaledHeavisideNet S).eval ![a, b] 0 =
      4 * (((a + 1) / 2) * ((b + 1) / 2) -
        (prodHeavisideNet S).eval ![(a + 1) / 2, (b + 1) / 2] 0) := by
    rw [eval_mulScaledHeavisideNet]
    ring
  rw [hpol, abs_mul, abs_of_pos (by norm_num)]
  calc 4 * |((a + 1) / 2) * ((b + 1) / 2) -
          (prodHeavisideNet S).eval ![(a + 1) / 2, (b + 1) / 2] 0|
      ≤ 4 * (7 * (2 : ℝ) ^ (-(S : ℤ))) :=
        mul_le_mul_of_nonneg_left (abs_mul_sub_prodHeavisideNet_le_base S hu hv) (by norm_num)
    _ = 28 * (2 : ℝ) ^ (-(S : ℤ)) := by ring

/-- Rescaled multiplication bound on `[-1, 1]^2` for `0 < S`. -/
theorem abs_mul_sub_mulScaledHeavisideNet_le {S : ℕ} (hS : 0 < S) {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    |a * b - (mulScaledHeavisideNet S).eval ![a, b] 0| ≤
      28 * (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by
  have h1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(S : ℤ)) := by positivity
  calc |a * b - (mulScaledHeavisideNet S).eval ![a, b] 0|
      ≤ 28 * (2 : ℝ) ^ (-(S : ℤ)) := abs_mul_sub_mulScaledHeavisideNet_le_base S ha hb
    _ ≤ 28 * (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num)

/-- Rescaled multiplication bound on `[-1, 1]^2` for all `S : ℕ`. -/
theorem abs_mul_sub_mulScaledHeavisideNet_le_all (S : ℕ) {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    |a * b - (mulScaledHeavisideNet S).eval ![a, b] 0| ≤
      28 * max 1 (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(S : ℤ)) := by positivity
  calc |a * b - (mulScaledHeavisideNet S).eval ![a, b] 0|
      ≤ 28 * (2 : ℝ) ^ (-(S : ℤ)) := abs_mul_sub_mulScaledHeavisideNet_le_base S ha hb
    _ ≤ 28 * max 1 (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by
        have hm : (1 : ℝ) ≤ max 1 (S : ℝ) := le_max_left _ _
        nlinarith

end Papers.arxiv_2606_16028
