module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Philipp Petersen,
   "Compositional Approximation Can Strictly Outperform Superpositional Approximation",
   arXiv:2606.08727, https://arxiv.org/abs/2606.08727. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08727.Defs
public import Papers.arxiv_2606_08727.HatConstruction
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic.Positivity

/-!
# Feedforward Neural Networks, Approximation Schemes, and ReLU Composition

Formalizes Definition 2.4 (`def:NNs`), Definition 2.5 (`def:NNSchemes`), elementary network
constructions (`zeroNet`, `idNet`, `reluScale`), and ReLU network composition (`lem:ReLUcomp`) of
Elbrächter and Petersen (arXiv:2606.08727), bridging directly to `TauCeti.Neuromanifold.MLPSpec`.

## Main declarations

- `Papers.arxiv_2606_08727.NeuralNet`: finite-depth feedforward neural network parameters with
  `L = depthMinusOne + 1 ≥ 1` affine layers, widths, weights, and biases, bridged via
  `toMLPSpec` and `toParameters` to `TauCeti.Neuromanifold.MLPSpec`.
- `Papers.arxiv_2606_08727.NeuralNet.realize`, `NeuralNet.realizeScalar`: network realization.
- `Papers.arxiv_2606_08727.NeuralNet.depth`, `connectivity`, `weightBound`: `L(Θ)`, `M(Θ)`,
  and `B(Θ)`.
- `Papers.arxiv_2606_08727.nnApproxSchemeFun`, `nnApproxScheme1D`, `nnApproxRateFun`,
  `nnApproxRate1D`: neural network approximation schemes and rates.
- `Papers.arxiv_2606_08727.zeroNet`, `idNet`, `reluScale`, `reluComp`: elementary networks,
  output scaling, and ReLU network composition (`reluComp_depth`, `reluComp_weightBound`,
  `reluComp_connectivity_le`, `reluComp_realize`).

## Source correspondence

- `arxiv_version.tex`:
  - `\label{def:NNs}`: `NeuralNet`, `NeuralNet.realize`, `NeuralNet.connectivity`,
    `NeuralNet.weightBound`.
  - `\label{def:NNSchemes}`: `nnApproxSchemeFun`, `nnApproxScheme1D`, `nnApproxRateFun`,
    `nnApproxRate1D`.
  - `\label{lem:ReLUcomp}`: `reluComp`, `reluComp_depth`, `reluComp_weightBound`,
    `reluComp_connectivity_le`, `reluComp_realize`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open MeasureTheory TauCeti.Neuromanifold
open scoped Finset

namespace Papers.arxiv_2606_08727

/-! ### 1. Neural Network Parameters and `TauCeti` `MLPSpec` Bridge -/

/-- A feedforward neural network (`def:NNs`) with input dimension `d`, output dimension `d'`,
and `L = depthMinusOne + 1 ≥ 1` affine layers. -/
structure NeuralNet (d d' : ℕ) where
  /-- One less than the network depth `L ≥ 1`. -/
  depthMinusOne : ℕ
  /-- Layer widths `N_0, …, N_L`. -/
  widths : Fin (depthMinusOne + 2) → ℕ
  /-- Input width equals `d`. -/
  h0 : widths 0 = d
  /-- Output width equals `d'`. -/
  hlast : widths (Fin.last (depthMinusOne + 1)) = d'
  /-- Weight matrices `W_i ∈ ℝ^{N_i × N_{i-1}}` for `i = 1, …, L`. -/
  weights : (i : Fin (depthMinusOne + 1)) →
    Matrix (Fin (widths i.succ)) (Fin (widths i.castSucc)) ℝ
  /-- Bias vectors `b_i ∈ ℝ^{N_i}` for `i = 1, …, L`. -/
  biases : (i : Fin (depthMinusOne + 1)) → Fin (widths i.succ) → ℝ

namespace NeuralNet

/-- The depth `L(Θ) = depthMinusOne + 1 ≥ 1` of a neural network `Θ`. -/
abbrev depth {d d' : ℕ} (Θ : NeuralNet d d') : ℕ := Θ.depthMinusOne + 1

/-- Definitional equation for `NeuralNet.depth`. -/
theorem depth_def {d d' : ℕ} (Θ : NeuralNet d d') : Θ.depth = Θ.depthMinusOne + 1 := rfl

/-- Depth is always at least `1`. -/
theorem one_le_depth {d d' : ℕ} (Θ : NeuralNet d d') : 1 ≤ Θ.depth := Nat.succ_pos _

/-- The `TauCeti.Neuromanifold.MLPSpec` associated with `Θ` and scalar activation `ρ`. -/
abbrev toMLPSpec {d d' : ℕ} (Θ : NeuralNet d d') (ρ : ℝ → ℝ) : MLPSpec ℝ Θ.depth where
  width := Θ.widths
  activation _ := ρ

/-- The `MLPSpec.Parameters` tuple associated with `Θ`. -/
def toParameters {d d' : ℕ} (Θ : NeuralNet d d') (ρ : ℝ → ℝ) :
    (Θ.toMLPSpec ρ).Parameters :=
  fun i ↦ (Θ.weights i, Θ.biases i)

/-- The realization `R_ρ(Θ) : (Fin d → ℝ) → (Fin d' → ℝ)` via `MLPSpec.realize`. -/
def realize {d d' : ℕ} (Θ : NeuralNet d d') (ρ : ℝ → ℝ) (x : Fin d → ℝ) : Fin d' → ℝ :=
  fun j ↦ (Θ.toMLPSpec ρ).realize (Θ.toParameters ρ)
    (x ∘ Fin.cast Θ.h0) (j.cast Θ.hlast.symm)

/-- Definitional equation for `NeuralNet.realize`. -/
theorem realize_def {d d' : ℕ} (Θ : NeuralNet d d') (ρ : ℝ → ℝ) (x : Fin d → ℝ) :
    Θ.realize ρ x = fun j ↦ (Θ.toMLPSpec ρ).realize (Θ.toParameters ρ)
      (x ∘ Fin.cast Θ.h0) (j.cast Θ.hlast.symm) := rfl

/-- Scalar realization `R_ρ(Θ)(x)_0` when `d = d' = 1`. -/
def realizeScalar (Θ : NeuralNet 1 1) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Θ.realize ρ (fun _ ↦ x) 0

/-- Definitional equation for `NeuralNet.realizeScalar`. -/
theorem realizeScalar_def (Θ : NeuralNet 1 1) (ρ : ℝ → ℝ) (x : ℝ) :
    Θ.realizeScalar ρ x = Θ.realize ρ (fun _ ↦ x) 0 := rfl

/-- Continuity of `MLPSpec.evalPrefix` when `ρ` is continuous. -/
private lemma continuous_evalPrefix {d d' : ℕ} (Θ : NeuralNet d d') {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (i : Fin (Θ.depth + 1)) :
    Continuous fun x : Fin (Θ.widths 0) → ℝ ↦
      (Θ.toMLPSpec ρ).evalPrefix (Θ.toParameters ρ) x i := by
  induction i using Fin.induction with
  | zero =>
    have heq : (fun x : Fin (Θ.widths 0) → ℝ ↦
        (Θ.toMLPSpec ρ).evalPrefix (Θ.toParameters ρ) x 0) = fun x ↦ x :=
      funext fun x ↦ MLPSpec.evalPrefix_zero (Θ.toMLPSpec ρ) (Θ.toParameters ρ) x
    rw [heq]
    exact continuous_id
  | succ i ih =>
    have hstep : (fun x : Fin (Θ.widths 0) → ℝ ↦
        (Θ.toMLPSpec ρ).evalPrefix (Θ.toParameters ρ) x i.succ) =
        fun x j ↦ (Θ.toMLPSpec ρ).layerActivation i
          ((Matrix.mulVec (Θ.toParameters ρ i).1
            ((Θ.toMLPSpec ρ).evalPrefix (Θ.toParameters ρ) x i.castSucc)) j +
            (Θ.toParameters ρ i).2 j) :=
      funext fun x ↦ MLPSpec.evalPrefix_succ (Θ.toMLPSpec ρ) (Θ.toParameters ρ) x i
    rw [hstep]
    refine continuous_pi fun j ↦ ?_
    have hact : Continuous ((Θ.toMLPSpec ρ).layerActivation i) := by
      by_cases hlt : i.1 + 1 < Θ.depth
      · rw [(Θ.toMLPSpec ρ).layerActivation_of_lt i hlt]; exact hρ
      · rw [(Θ.toMLPSpec ρ).layerActivation_of_val_add_one_eq i (by omega)]; exact continuous_id
    refine hact.comp ?_
    have hmul : Continuous fun x : Fin (Θ.widths 0) → ℝ ↦
        Matrix.mulVec (Θ.toParameters ρ i).1
          ((Θ.toMLPSpec ρ).evalPrefix (Θ.toParameters ρ) x i.castSucc) j := by
      simp only [Matrix.mulVec, dotProduct]
      have hsum : ∀ s : Finset (Fin (Θ.widths i.castSucc)),
          Continuous fun x : Fin (Θ.widths 0) → ℝ ↦
          ∑ k ∈ s, (Θ.toParameters ρ i).1 j k *
            (Θ.toMLPSpec ρ).evalPrefix (Θ.toParameters ρ) x i.castSucc k := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp [continuous_const]
        | insert k s hks ihs =>
          simp only [Finset.sum_insert hks]
          exact (continuous_const.mul ((continuous_apply k).comp ih)).add ihs
      exact hsum Finset.univ
    exact hmul.add continuous_const

/-- `Θ.realize ρ` is continuous whenever `ρ` is continuous. -/
@[fun_prop] theorem realize_continuous {d d' : ℕ} (Θ : NeuralNet d d') {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) : Continuous (Θ.realize ρ) := by
  refine continuous_pi fun j ↦ ?_
  have h1 : Continuous fun y : Fin (Θ.widths 0) → ℝ ↦
      (Θ.toMLPSpec ρ).realize (Θ.toParameters ρ) y (j.cast Θ.hlast.symm) := by
    have heq : (fun y : Fin (Θ.widths 0) → ℝ ↦
        (Θ.toMLPSpec ρ).realize (Θ.toParameters ρ) y (j.cast Θ.hlast.symm)) =
        fun y ↦ (Θ.toMLPSpec ρ).evalPrefix (Θ.toParameters ρ) y
          (Fin.last Θ.depth) (j.cast Θ.hlast.symm) :=
      funext fun y ↦ congrFun (MLPSpec.realize_def (Θ.toMLPSpec ρ) (Θ.toParameters ρ) y) _
    rw [heq]
    exact (continuous_apply _).comp (continuous_evalPrefix Θ hρ (Fin.last Θ.depth))
  have h2 : Continuous fun x : Fin d → ℝ ↦ x ∘ Fin.cast Θ.h0 :=
    continuous_pi fun k ↦ continuous_apply (k.cast Θ.h0)
  exact h1.comp h2

/-- `Θ.realizeScalar ρ` is continuous whenever `ρ` is continuous. -/
@[fun_prop] theorem realizeScalar_continuous (Θ : NeuralNet 1 1) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) : Continuous (Θ.realizeScalar ρ) := by
  have h1 : Continuous fun x : ℝ ↦ (fun _ : Fin 1 ↦ x) := continuous_pi fun _ ↦ continuous_id
  exact (continuous_apply 0).comp ((Θ.realize_continuous hρ).comp h1)

lemma evalPrefix_succ_at {d d' : ℕ} (Θ : NeuralNet d d') (ρ : ℝ → ℝ)
    (x : Fin ((Θ.toMLPSpec ρ).width 0) → ℝ) (k : ℕ) (hk : k < Θ.depthMinusOne + 1)
    {hk1 : k + 1 < Θ.depthMinusOne + 2}
    (r : Fin (Θ.widths ⟨k + 1, hk1⟩))
    (hk0 : k < Θ.depthMinusOne + 2 := Nat.lt_succ_of_lt hk) :
    (Θ.toMLPSpec ρ).evalPrefix (Θ.toParameters ρ) x ⟨k + 1, hk1⟩ r =
      (Θ.toMLPSpec ρ).layerActivation ⟨k, hk⟩
        (Matrix.mulVec (Θ.weights ⟨k, hk⟩)
          ((Θ.toMLPSpec ρ).evalPrefix (Θ.toParameters ρ) x ⟨k, hk0⟩) r +
          Θ.biases ⟨k, hk⟩ r) := by
  change (Θ.toMLPSpec ρ).evalPrefix (Θ.toParameters ρ) x (⟨k, hk⟩ : Fin Θ.depth).succ r = _
  rw [MLPSpec.evalPrefix_succ]
  rfl

lemma realize_at {d d' : ℕ} (Θ : NeuralNet d d') (ρ : ℝ → ℝ) (x : Fin d → ℝ)
    (j : Fin d') (k : ℕ) (hk : k = Θ.depth)
    {hk1 : k < Θ.depthMinusOne + 2}
    (r : Fin (Θ.widths ⟨k, hk1⟩))
    (hr : r.1 = (j.cast Θ.hlast.symm).1) :
    Θ.realize ρ x j =
      (Θ.toMLPSpec ρ).evalPrefix (Θ.toParameters ρ) (x ∘ Fin.cast Θ.h0) ⟨k, hk1⟩ r := by
  rw [NeuralNet.realize_def]; dsimp only; rw [MLPSpec.realize_def]
  have hfin : (Fin.last Θ.depth : Fin (Θ.depth + 1)) = ⟨k, hk1⟩ := by
    ext; dsimp [Fin.last]; exact hk.symm
  cases hfin
  have hr' : j.cast Θ.hlast.symm = r := Fin.ext hr.symm
  rw [hr']; rfl

/-- Number of nonzero entries of a matrix. -/
def nonZeroMatrixCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ 0).card

/-- Number of nonzero entries of a vector. -/
def nonZeroVecCount {m : ℕ} (b : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ b i ≠ 0).card

/-- Total connectivity `M(Θ) = ∑ (‖W_i‖_0 + ‖b_i‖_0)`. -/
def connectivity {d d' : ℕ} (Θ : NeuralNet d d') : ℕ :=
  ∑ i : Fin Θ.depth, (nonZeroMatrixCount (Θ.weights i) + nonZeroVecCount (Θ.biases i))

/-- Definitional equation for `NeuralNet.connectivity`. -/
theorem connectivity_def {d d' : ℕ} (Θ : NeuralNet d d') :
    Θ.connectivity =
      ∑ i : Fin Θ.depth, (nonZeroMatrixCount (Θ.weights i) + nonZeroVecCount (Θ.biases i)) :=
  rfl

private lemma nonZeroMatrixCount_smul_le {m n : ℕ} (a : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    nonZeroMatrixCount (a • A) ≤ nonZeroMatrixCount A :=
  Finset.card_le_card fun _ hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.smul_apply, smul_eq_mul,
      ne_eq] at hp ⊢
    exact right_ne_zero_of_mul hp

private lemma nonZeroVecCount_smul_le {m : ℕ} (a : ℝ) (b : Fin m → ℝ) :
    nonZeroVecCount (a • b) ≤ nonZeroVecCount b :=
  Finset.card_le_card fun _ hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul,
      ne_eq] at hi ⊢
    exact right_ne_zero_of_mul hi

/-- Maximum weight/bias magnitude `B(Θ) = max_i max{‖W_i‖_∞, ‖b_i‖_∞}` (taken in `ℝ≥0` so empty
matrices/vectors contribute `0`). -/
def weightBound {d d' : ℕ} (Θ : NeuralNet d d') : ℝ :=
  (Finset.univ.sup fun i : Fin Θ.depth ↦
    max (Finset.univ.sup fun p : Fin (Θ.widths i.succ) × Fin (Θ.widths i.castSucc) ↦
          ‖Θ.weights i p.1 p.2‖₊)
        (Finset.univ.sup fun j : Fin (Θ.widths i.succ) ↦ ‖Θ.biases i j‖₊) : NNReal)

/-- `0 ≤ Θ.weightBound`. -/
theorem weightBound_nonneg {d d' : ℕ} (Θ : NeuralNet d d') : 0 ≤ Θ.weightBound :=
  NNReal.coe_nonneg _

/-- Every weight entry has absolute value at most `Θ.weightBound`. -/
theorem abs_weight_le_weightBound {d d' : ℕ} (Θ : NeuralNet d d') (i : Fin Θ.depth)
    (j : Fin (Θ.widths i.succ)) (k : Fin (Θ.widths i.castSucc)) :
    |Θ.weights i j k| ≤ Θ.weightBound := by
  let g : Fin Θ.depth → NNReal := fun l ↦
    max (Finset.univ.sup fun p : Fin (Θ.widths l.succ) × Fin (Θ.widths l.castSucc) ↦
          ‖Θ.weights l p.1 p.2‖₊)
        (Finset.univ.sup fun r : Fin (Θ.widths l.succ) ↦ ‖Θ.biases l r‖₊)
  have h1 : ‖Θ.weights i j k‖₊ ≤ Finset.univ.sup fun
      p : Fin (Θ.widths i.succ) × Fin (Θ.widths i.castSucc) ↦ ‖Θ.weights i p.1 p.2‖₊ :=
    Finset.le_sup (f := fun p : Fin (Θ.widths i.succ) × Fin (Θ.widths i.castSucc) ↦
      ‖Θ.weights i p.1 p.2‖₊) (Finset.mem_univ (j, k))
  have hnn : (‖Θ.weights i j k‖₊ : ℝ) ≤ Θ.weightBound := NNReal.coe_le_coe.mpr
    ((h1.trans (le_max_left _ _)).trans (Finset.le_sup (f := g) (Finset.mem_univ i)))
  rwa [coe_nnNorm, Real.norm_eq_abs] at hnn

/-- Every bias entry has absolute value at most `Θ.weightBound`. -/
theorem abs_bias_le_weightBound {d d' : ℕ} (Θ : NeuralNet d d') (i : Fin Θ.depth)
    (j : Fin (Θ.widths i.succ)) : |Θ.biases i j| ≤ Θ.weightBound := by
  let g : Fin Θ.depth → NNReal := fun l ↦
    max (Finset.univ.sup fun p : Fin (Θ.widths l.succ) × Fin (Θ.widths l.castSucc) ↦
          ‖Θ.weights l p.1 p.2‖₊)
        (Finset.univ.sup fun r : Fin (Θ.widths l.succ) ↦ ‖Θ.biases l r‖₊)
  have h1 : ‖Θ.biases i j‖₊ ≤ Finset.univ.sup fun r : Fin (Θ.widths i.succ) ↦ ‖Θ.biases i r‖₊ :=
    Finset.le_sup (f := fun r : Fin (Θ.widths i.succ) ↦ ‖Θ.biases i r‖₊) (Finset.mem_univ j)
  have hnn : (‖Θ.biases i j‖₊ : ℝ) ≤ Θ.weightBound := NNReal.coe_le_coe.mpr
    ((h1.trans (le_max_right _ _)).trans (Finset.le_sup (f := g) (Finset.mem_univ i)))
  rwa [coe_nnNorm, Real.norm_eq_abs] at hnn

/-- Characterization of `Θ.weightBound ≤ B`. -/
theorem weightBound_le_iff {d d' : ℕ} (Θ : NeuralNet d d') {B : ℝ} (hB : 0 ≤ B) :
    Θ.weightBound ≤ B ↔
      (∀ i j k, |Θ.weights i j k| ≤ B) ∧ (∀ i j, |Θ.biases i j| ≤ B) := by
  refine ⟨fun h ↦ ⟨fun i j k ↦ (Θ.abs_weight_le_weightBound i j k).trans h,
      fun i j ↦ (Θ.abs_bias_le_weightBound i j).trans h⟩, ?_⟩
  rintro ⟨hw, hb⟩
  rw [← Real.coe_toNNReal B hB]; change ((_ : NNReal) : ℝ) ≤ ((B.toNNReal : NNReal) : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ max_le
    (Finset.sup_le fun p _ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal B hB]
      exact hw _ _ _)
    (Finset.sup_le fun j _ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal B hB]
      exact hb _ _)

end NeuralNet

/-! ### 2. Neural Network Approximation Schemes (`def:NNSchemes`) -/

section NNSchemes

/-- Neural network approximation scheme `N(ρ, π)` on a function space `H` embedded into
`(↥Ω → Fin d' → ℝ)` via `toFun` (`def:NNSchemes`): `M`-sparse networks with depth
`L(Θ) ≤ π(log M)` and weight bound `B(Θ) ≤ π(M)`. -/
def nnApproxSchemeFun {H : Type*} {d d' : ℕ} (Ω : Set (Fin d → ℝ))
    (toFun : H → ↥Ω → Fin d' → ℝ) (ρ : ℝ → ℝ) (π : Polynomial ℝ) : ApproxScheme H :=
  fun M ↦ { g : H | ∃ Θ : NeuralNet d d',
    Θ.connectivity ≤ M ∧
    (Θ.depth : ℝ) ≤ π.eval (Real.log (M : ℝ)) ∧
    Θ.weightBound ≤ π.eval (M : ℝ) ∧
    toFun g = fun x ↦ Θ.realize ρ x.1 }

/-- Definitional equation for `nnApproxSchemeFun`. -/
theorem nnApproxSchemeFun_def {H : Type*} {d d' : ℕ} (Ω : Set (Fin d → ℝ))
    (toFun : H → ↥Ω → Fin d' → ℝ) (ρ : ℝ → ℝ) (π : Polynomial ℝ) (M : ℕ) :
    nnApproxSchemeFun Ω toFun ρ π M = { g : H | ∃ Θ : NeuralNet d d',
      Θ.connectivity ≤ M ∧ (Θ.depth : ℝ) ≤ π.eval (Real.log (M : ℝ)) ∧
      Θ.weightBound ≤ π.eval (M : ℝ) ∧ toFun g = fun x ↦ Θ.realize ρ x.1 } := rfl

/-- Neural network approximation rate `γ_ρ^{NN}(C)` (`def:NNSchemes`). -/
def nnApproxRateFun {H : Type*} [NormedAddCommGroup H] {d d' : ℕ} (Ω : Set (Fin d → ℝ))
    (toFun : H → ↥Ω → Fin d' → ℝ) (ρ : ℝ → ℝ) (C : Set H) : EReal :=
  ⨆ (π : Polynomial ℝ) (_ : IsNonnegPoly π), approxRate C (nnApproxSchemeFun Ω toFun ρ π)

/-- Definitional equation for `nnApproxRateFun`. -/
theorem nnApproxRateFun_def {H : Type*} [NormedAddCommGroup H] {d d' : ℕ} (Ω : Set (Fin d → ℝ))
    (toFun : H → ↥Ω → Fin d' → ℝ) (ρ : ℝ → ℝ) (C : Set H) :
    nnApproxRateFun Ω toFun ρ C =
      ⨆ (π : Polynomial ℝ) (_ : IsNonnegPoly π), approxRate C (nnApproxSchemeFun Ω toFun ρ π) :=
  rfl

/-- Every continuous function on `ℝ` belongs to `L^2([0, 1])`. -/
theorem memLp_continuous_unitInterval {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 unitIntervalMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hC x hx)

/-- Concrete `L^2([0, 1])` 1D neural network approximation scheme `N(ρ, π)` (`def:NNSchemes`). -/
def nnApproxScheme1D (ρ : ℝ → ℝ) (hρ : Continuous ρ) (π : Polynomial ℝ) :
    ApproxScheme (Lp ℝ 2 unitIntervalMeasure) :=
  fun M ↦ { g : Lp ℝ 2 unitIntervalMeasure | ∃ Θ : NeuralNet 1 1,
    Θ.connectivity ≤ M ∧ (Θ.depth : ℝ) ≤ π.eval (Real.log (M : ℝ)) ∧
    Θ.weightBound ≤ π.eval (M : ℝ) ∧
    g = MemLp.toLp (Θ.realizeScalar ρ)
      (memLp_continuous_unitInterval (Θ.realizeScalar_continuous hρ)) }

/-- Definitional equation for `nnApproxScheme1D`. -/
theorem nnApproxScheme1D_def (ρ : ℝ → ℝ) (hρ : Continuous ρ) (π : Polynomial ℝ) (M : ℕ) :
    nnApproxScheme1D ρ hρ π M = { g : Lp ℝ 2 unitIntervalMeasure | ∃ Θ : NeuralNet 1 1,
      Θ.connectivity ≤ M ∧ (Θ.depth : ℝ) ≤ π.eval (Real.log (M : ℝ)) ∧
      Θ.weightBound ≤ π.eval (M : ℝ) ∧
      g = MemLp.toLp (Θ.realizeScalar ρ)
        (memLp_continuous_unitInterval (Θ.realizeScalar_continuous hρ)) } := rfl

/-- Concrete `L^2([0, 1])` 1D neural network approximation rate `γ_ρ^{NN}(C)`. -/
def nnApproxRate1D (ρ : ℝ → ℝ) (hρ : Continuous ρ) (C : Set (Lp ℝ 2 unitIntervalMeasure)) :
    EReal :=
  ⨆ (π : Polynomial ℝ) (_ : IsNonnegPoly π), approxRate C (nnApproxScheme1D ρ hρ π)

/-- Definitional equation for `nnApproxRate1D`. -/
theorem nnApproxRate1D_def (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (C : Set (Lp ℝ 2 unitIntervalMeasure)) :
    nnApproxRate1D ρ hρ C =
      ⨆ (π : Polynomial ℝ) (_ : IsNonnegPoly π), approxRate C (nnApproxScheme1D ρ hρ π) := rfl

/-- `nnApproxRate1D` is antitone in `C`. -/
theorem nnApproxRate1D_anti_set (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    {C₁ C₂ : Set (Lp ℝ 2 unitIntervalMeasure)} (hC : C₁ ⊆ C₂) :
    nnApproxRate1D ρ hρ C₂ ≤ nnApproxRate1D ρ hρ C₁ :=
  iSup₂_le fun π hπ ↦ (approxRate_anti_set hC _).trans (le_iSup₂_of_le π hπ le_rfl)

/-- Lower bound helper for `nnApproxRate1D`: if a fixed `π ∈ \cP_+` achieves error
`≤ C₀ * M ^ (-γ)` eventually under `nnApproxScheme1D ρ hρ π`, then
`(γ : EReal) ≤ nnApproxRate1D ρ hρ C`. -/
theorem le_nnApproxRate1D_of_eventually {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    {C : Set (Lp ℝ 2 unitIntervalMeasure)} {π : Polynomial ℝ} (hπ : IsNonnegPoly π)
    {γ C₀ : ℝ} (hγ : 0 < γ) (hC₀ : 0 < C₀)
    (hev : ∀ᶠ M : ℕ in Filter.atTop,
      schemeError C (nnApproxScheme1D ρ hρ π) M ≤ ENNReal.ofReal (C₀ * (M : ℝ) ^ (-γ))) :
    (γ : EReal) ≤ nnApproxRate1D ρ hρ C :=
  (le_approxRate_of_eventually hγ hC₀ hev).trans (le_iSup₂_of_le π hπ le_rfl)

end NNSchemes

/-! ### 3. Elementary Networks and Scaling -/

section ElementaryNetworks

/-- The depth-1 zero network realizing the constant `0` map. -/
def zeroNet (d d' : ℕ) : NeuralNet d d' where
  depthMinusOne := 0
  widths := ![d, d']
  h0 := rfl
  hlast := rfl
  weights _ := 0
  biases _ := 0

@[simp] theorem zeroNet_depth (d d' : ℕ) : (zeroNet d d').depth = 1 := rfl

@[simp] theorem zeroNet_connectivity (d d' : ℕ) : (zeroNet d d').connectivity = 0 := by
  simp [zeroNet, NeuralNet.connectivity, NeuralNet.nonZeroMatrixCount, NeuralNet.nonZeroVecCount]

@[simp] theorem zeroNet_weightBound (d d' : ℕ) : (zeroNet d d').weightBound = 0 := by
  have hle : (zeroNet d d').weightBound ≤ 0 :=
    ((zeroNet d d').weightBound_le_iff le_rfl).mpr
      ⟨fun i j k ↦ by change |(0 : ℝ)| ≤ 0; simp,
       fun i j ↦ by change |(0 : ℝ)| ≤ 0; simp⟩
  exact le_antisymm hle (zeroNet d d').weightBound_nonneg

@[simp] theorem zeroNet_realize (d d' : ℕ) (ρ : ℝ → ℝ) (x : Fin d → ℝ) :
    (zeroNet d d').realize ρ x = 0 := by
  ext j
  let x0 : Fin (((zeroNet d d').toMLPSpec ρ).width 0) → ℝ := x ∘ Fin.cast (zeroNet d d').h0
  rw [NeuralNet.realize_at (zeroNet d d') ρ x j 1 rfl (j.cast (zeroNet d d').hlast.symm) rfl]
  rw [NeuralNet.evalPrefix_succ_at (zeroNet d d') ρ x0 0 (Nat.succ_pos _)
    (j.cast (zeroNet d d').hlast.symm)]
  rw [MLPSpec.layerActivation_of_val_add_one_eq _ _ (by simp [NeuralNet.depth])]
  dsimp only [id_eq]
  change Matrix.mulVec (fun (_ : Fin d') (_ : Fin d) ↦ (0 : ℝ)) _ j + (0 : Fin d' → ℝ) j = 0
  simp [Matrix.mulVec, dotProduct]

/-- The depth-1 identity network `idNet d` realizing `x ↦ x` for any activation `ρ`. -/
def idNet (d : ℕ) : NeuralNet d d where
  depthMinusOne := 0
  widths := ![d, d]
  h0 := rfl
  hlast := rfl
  weights _ := Matrix.of fun j k ↦ if j.1 = k.1 then 1 else 0
  biases _ := 0

@[simp] theorem idNet_depth (d : ℕ) : (idNet d).depth = 1 := rfl

theorem idNet_connectivity (d : ℕ) : (idNet d).connectivity = d := by
  rw [NeuralNet.connectivity_def]
  change (∑ i : Fin 1, (NeuralNet.nonZeroMatrixCount ((idNet d).weights i) +
      NeuralNet.nonZeroVecCount ((idNet d).biases i))) = d
  rw [Fin.sum_univ_one]
  have hbias : NeuralNet.nonZeroVecCount ((idNet d).biases (0 : Fin 1)) = 0 := by
    change (Finset.univ.filter fun i : Fin d ↦ (0 : ℝ) ≠ 0).card = 0; simp
  rw [hbias, add_zero]
  change (Finset.univ.filter fun p : Fin d × Fin d ↦
    (if p.1.1 = p.2.1 then (1 : ℝ) else 0) ≠ 0).card = d
  have hcard : (Finset.univ.filter fun p : Fin d × Fin d ↦
      (if p.1.1 = p.2.1 then (1 : ℝ) else 0) ≠ 0) = Finset.univ.image (fun j : Fin d ↦ (j, j)) := by
    ext ⟨j, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h; split_ifs at h with hjk
      · exact ⟨j, Fin.ext hjk ▸ ⟨rfl, rfl⟩⟩
      · exact absurd rfl h
    · rintro ⟨i, rfl, rfl⟩; simp
  rw [hcard, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_univ,
    Fintype.card_fin]

theorem idNet_weightBound_le (d : ℕ) : (idNet d).weightBound ≤ 1 := by
  refine ((idNet d).weightBound_le_iff zero_le_one).mpr ⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩
  · change |if j.1 = k.1 then (1 : ℝ) else 0| ≤ 1; split_ifs <;> norm_num
  · change |(0 : ℝ)| ≤ 1; simp

@[simp] theorem idNet_realize (d : ℕ) (ρ : ℝ → ℝ) (x : Fin d → ℝ) :
    (idNet d).realize ρ x = x := by
  ext j
  let x0 : Fin (((idNet d).toMLPSpec ρ).width 0) → ℝ := x ∘ Fin.cast (idNet d).h0
  let r0 : Fin ((idNet d).widths ⟨1, Nat.lt_succ_self 1⟩) := j.cast (idNet d).hlast.symm
  rw [NeuralNet.realize_at (idNet d) ρ x j 1 rfl r0 rfl]
  rw [NeuralNet.evalPrefix_succ_at (idNet d) ρ x0 0 (Nat.succ_pos _) r0]
  rw [MLPSpec.layerActivation_of_val_add_one_eq _ _ rfl]; dsimp only [id_eq]
  have hev0 : ((idNet d).toMLPSpec ρ).evalPrefix ((idNet d).toParameters ρ) x0
      ⟨0, Nat.lt_succ_of_lt (Nat.succ_pos _)⟩ = x0 := MLPSpec.evalPrefix_zero _ _ x0
  rw [hev0]
  simp only [Matrix.mulVec, dotProduct]
  change (∑ i : Fin d, (if j.1 = i.1 then (1 : ℝ) else 0) * x i) + (0 : ℝ) = x j
  simp [Fin.val_inj]

/-- Output scaling `reluScale a Φ` multiplying the final layer weights and biases by `a`. -/
def reluScale {d d' : ℕ} (a : ℝ) (Φ : NeuralNet d d') : NeuralNet d d' where
  depthMinusOne := Φ.depthMinusOne
  widths := Φ.widths
  h0 := Φ.h0
  hlast := Φ.hlast
  weights i := if i = Fin.last Φ.depthMinusOne then a • Φ.weights i else Φ.weights i
  biases i := if i = Fin.last Φ.depthMinusOne then a • Φ.biases i else Φ.biases i

@[simp] theorem reluScale_depth {d d' : ℕ} (a : ℝ) (Φ : NeuralNet d d') :
    (reluScale a Φ).depth = Φ.depth := rfl

theorem reluScale_connectivity_le {d d' : ℕ} (a : ℝ) (Φ : NeuralNet d d') :
    (reluScale a Φ).connectivity ≤ Φ.connectivity := by
  refine Finset.sum_le_sum fun i _ ↦ ?_; dsimp [reluScale]; split_ifs
  · exact add_le_add (NeuralNet.nonZeroMatrixCount_smul_le a _)
      (NeuralNet.nonZeroVecCount_smul_le a _)
  · exact le_rfl

theorem reluScale_weightBound_le {d d' : ℕ} (a : ℝ) (Φ : NeuralNet d d') :
    (reluScale a Φ).weightBound ≤ max 1 |a| * Φ.weightBound := by
  have hB : 0 ≤ max 1 |a| * Φ.weightBound :=
    mul_nonneg (le_trans zero_le_one (le_max_left _ _)) Φ.weightBound_nonneg
  refine ((reluScale a Φ).weightBound_le_iff hB).mpr ⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩
  · rcases i with ⟨iv, hiv⟩; have hiv' : iv < Φ.depthMinusOne + 1 := hiv; dsimp [reluScale]
    split_ifs
    · change |a * Φ.weights ⟨iv, hiv'⟩ j k| ≤ max 1 |a| * Φ.weightBound; rw [abs_mul]
      exact mul_le_mul (le_max_right _ _) (Φ.abs_weight_le_weightBound ⟨iv, hiv'⟩ j k)
        (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
    · exact (Φ.abs_weight_le_weightBound ⟨iv, hiv'⟩ j k).trans
        (le_mul_of_one_le_left Φ.weightBound_nonneg (le_max_left _ _))
  · rcases i with ⟨iv, hiv⟩; have hiv' : iv < Φ.depthMinusOne + 1 := hiv; dsimp [reluScale]
    split_ifs
    · change |a * Φ.biases ⟨iv, hiv'⟩ j| ≤ max 1 |a| * Φ.weightBound; rw [abs_mul]
      exact mul_le_mul (le_max_right _ _) (Φ.abs_bias_le_weightBound ⟨iv, hiv'⟩ j)
        (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
    · exact (Φ.abs_bias_le_weightBound ⟨iv, hiv'⟩ j).trans
        (le_mul_of_one_le_left Φ.weightBound_nonneg (le_max_left _ _))

theorem reluScale_realize {d d' : ℕ} (a : ℝ) (Φ : NeuralNet d d') (ρ : ℝ → ℝ) (x : Fin d → ℝ) :
    (reluScale a Φ).realize ρ x = a • Φ.realize ρ x := by
  have hpref : ∀ i : Fin (Φ.depth + 1), i ≤ (Fin.last Φ.depthMinusOne).castSucc →
      ((reluScale a Φ).toMLPSpec ρ).evalPrefix ((reluScale a Φ).toParameters ρ)
          (x ∘ Fin.cast Φ.h0) i =
        (Φ.toMLPSpec ρ).evalPrefix (Φ.toParameters ρ) (x ∘ Fin.cast Φ.h0) i := by
    intro i hi
    refine MLPSpec.evalPrefix_congr _ _ i fun j hj ↦ ?_
    have hj_ne : j ≠ Fin.last Φ.depthMinusOne := by
      intro heq; subst heq
      exact absurd (hj.trans_le hi) (lt_irrefl _)
    dsimp [NeuralNet.toParameters, reluScale]
    split_ifs with h1 <;> first | exact absurd h1 hj_ne | rfl
  ext j
  have hd : Φ.depth = Φ.depthMinusOne + 1 := rfl
  have hd_rs : (reluScale a Φ).depth = Φ.depthMinusOne + 1 := rfl
  have hk_lt2 : Φ.depthMinusOne < Φ.depthMinusOne + 1 := Nat.lt_succ_self _
  have hk1_2 : Φ.depthMinusOne + 1 < Φ.depthMinusOne + 2 := Nat.lt_succ_self _
  have hk0_2 : Φ.depthMinusOne < Φ.depthMinusOne + 2 := Nat.lt_succ_of_lt hk_lt2
  let x1 : Fin (((reluScale a Φ).toMLPSpec ρ).width 0) → ℝ :=
    x ∘ Fin.cast (reluScale a Φ).h0
  let x2 : Fin ((Φ.toMLPSpec ρ).width 0) → ℝ := x ∘ Fin.cast Φ.h0
  let r1 : Fin ((reluScale a Φ).widths ⟨Φ.depthMinusOne + 1, hk1_2⟩) :=
    j.cast (reluScale a Φ).hlast.symm
  let r2 : Fin (Φ.widths ⟨Φ.depthMinusOne + 1, hk1_2⟩) := j.cast Φ.hlast.symm
  rw [NeuralNet.realize_at (reluScale a Φ) ρ x j (Φ.depthMinusOne + 1) hd_rs r1 rfl]
  rw [NeuralNet.evalPrefix_succ_at (reluScale a Φ) ρ x1 Φ.depthMinusOne hk_lt2 r1 hk0_2]
  rw [MLPSpec.layerActivation_of_val_add_one_eq _ _ rfl]
  dsimp only [id_eq]
  rw [Pi.smul_apply, smul_eq_mul,
    NeuralNet.realize_at Φ ρ x j (Φ.depthMinusOne + 1) hd r2 rfl]
  rw [NeuralNet.evalPrefix_succ_at Φ ρ x2 Φ.depthMinusOne hk_lt2 r2 hk0_2]
  rw [MLPSpec.layerActivation_of_val_add_one_eq _ _ rfl]
  dsimp only [id_eq]
  have hpref_last : ((reluScale a Φ).toMLPSpec ρ).evalPrefix ((reluScale a Φ).toParameters ρ)
        x1 ⟨Φ.depthMinusOne, hk0_2⟩ =
      (Φ.toMLPSpec ρ).evalPrefix (Φ.toParameters ρ) x2 ⟨Φ.depthMinusOne, hk0_2⟩ :=
    hpref (Fin.last Φ.depthMinusOne).castSucc le_rfl
  rw [hpref_last]
  let iRS : Fin (reluScale a Φ).depth := ⟨Φ.depthMinusOne, hk_lt2⟩
  let iPhi : Fin Φ.depth := ⟨Φ.depthMinusOne, hk_lt2⟩
  have hcw : (reluScale a Φ).widths iRS.castSucc = Φ.widths iPhi.castSucc := rfl
  have hsum : Matrix.mulVec ((reluScale a Φ).weights iRS)
        ((Φ.toMLPSpec ρ).evalPrefix (Φ.toParameters ρ) x2 ⟨Φ.depthMinusOne, hk0_2⟩) r1 =
      a * Matrix.mulVec (Φ.weights iPhi)
        ((Φ.toMLPSpec ρ).evalPrefix (Φ.toParameters ρ) x2 ⟨Φ.depthMinusOne, hk0_2⟩) r2 := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Fintype.sum_equiv (Fin.castOrderIso hcw).toEquiv _ _ fun c ↦ ?_
    have hc : ((Fin.castOrderIso hcw).toEquiv c) = c.cast hcw := rfl
    rw [hc]
    have hw_entry : (reluScale a Φ).weights iRS r1 c = a * Φ.weights iPhi r2 (c.cast hcw) := by
      dsimp [reluScale, iRS, iPhi]
      split_ifs with h1
      · rfl
      · exact absurd (Fin.ext rfl) h1
    have hv_entry : (Φ.toMLPSpec ρ).evalPrefix (Φ.toParameters ρ) x2 ⟨Φ.depthMinusOne, hk0_2⟩ c =
        (Φ.toMLPSpec ρ).evalPrefix (Φ.toParameters ρ) x2 ⟨Φ.depthMinusOne, hk0_2⟩
          (c.cast hcw) := rfl
    rw [hw_entry, ← hv_entry]
    ring
  have hb_entry : (reluScale a Φ).biases iRS r1 = a * Φ.biases iPhi r2 := by
    dsimp [reluScale, iRS, iPhi]
    split_ifs with h1
    · rfl
    · exact absurd (Fin.ext rfl) h1
  have hres : Matrix.mulVec ((reluScale a Φ).weights iRS)
        ((Φ.toMLPSpec ρ).evalPrefix (Φ.toParameters ρ) x2 ⟨Φ.depthMinusOne, hk0_2⟩) r1 +
      (reluScale a Φ).biases iRS r1 =
    a * (Matrix.mulVec (Φ.weights iPhi)
        ((Φ.toMLPSpec ρ).evalPrefix (Φ.toParameters ρ) x2 ⟨Φ.depthMinusOne, hk0_2⟩) r2 +
      Φ.biases iPhi r2) := by
    rw [hsum, hb_entry]; ring
  exact hres

end ElementaryNetworks

/-! ### 4. ReLU Composition (`lem:ReLUcomp`) -/

section ReLUComp

/-- Layer widths of the composed ReLU network `reluComp Φ₁ Φ₂`. -/
def compWidths {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (i : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 3)) : ℕ :=
  if h1 : i.1 ≤ Φ₁.depthMinusOne then Φ₁.widths ⟨i.1, by omega⟩
  else if h2 : i.1 = Φ₁.depthMinusOne + 1 then d' + d'
  else Φ₂.widths ⟨i.1 - (Φ₁.depthMinusOne + 1), by omega⟩

lemma compWidths_le_fin {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (k : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 3)) (hk : k.1 ≤ Φ₁.depthMinusOne) :
    compWidths Φ₁ Φ₂ k = Φ₁.widths ⟨k.1, by omega⟩ := by simp [compWidths, hk]
lemma compWidths_mid_fin {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (k : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 3)) (hk : k.1 = Φ₁.depthMinusOne + 1) :
    compWidths Φ₁ Φ₂ k = d' + d' := by dsimp [compWidths]; split_ifs <;> first | rfl | omega
lemma compWidths_gt_fin {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (k : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 3)) (hk : Φ₁.depthMinusOne + 1 < k.1) :
    compWidths Φ₁ Φ₂ k = Φ₂.widths ⟨k.1 - (Φ₁.depthMinusOne + 1), by omega⟩ := by
  dsimp [compWidths]; split_ifs <;> [omega; omega; rfl]

/-- Layer weight matrices of the composed ReLU network `reluComp Φ₁ Φ₂`. -/
def compWeight {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (i : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2)) :
    Matrix (Fin (compWidths Φ₁ Φ₂ i.succ)) (Fin (compWidths Φ₁ Φ₂ i.castSucc)) ℝ :=
  Matrix.of fun r c ↦
    if h1 : i.1 < Φ₁.depthMinusOne then
      have hc : compWidths Φ₁ Φ₂ i.castSucc = Φ₁.widths ⟨i.1, by omega⟩ :=
        compWidths_le_fin Φ₁ Φ₂ i.castSucc (by simp [h1.le])
      have hr : compWidths Φ₁ Φ₂ i.succ = Φ₁.widths ⟨i.1 + 1, by omega⟩ :=
        compWidths_le_fin Φ₁ Φ₂ i.succ (by simp [h1])
      Φ₁.weights ⟨i.1, by omega⟩ (r.cast hr) (c.cast hc)
    else if h2 : i.1 = Φ₁.depthMinusOne then
      have hc : compWidths Φ₁ Φ₂ i.castSucc = Φ₁.widths ⟨Φ₁.depthMinusOne, by omega⟩ :=
        (compWidths_le_fin Φ₁ Φ₂ i.castSucc (by simp [h2])).trans
          (congrArg Φ₁.widths (Fin.ext (by simp [h2])))
      have hr : compWidths Φ₁ Φ₂ i.succ = d' + d' := compWidths_mid_fin Φ₁ Φ₂ i.succ (by simp [h2])
      match finSumFinEquiv.symm (r.cast hr) with
      | Sum.inl k => Φ₁.weights (Fin.last Φ₁.depthMinusOne) (k.cast Φ₁.hlast.symm) (c.cast hc)
      | Sum.inr k => -(Φ₁.weights (Fin.last Φ₁.depthMinusOne) (k.cast Φ₁.hlast.symm) (c.cast hc))
    else if h3 : i.1 = Φ₁.depthMinusOne + 1 then
      have hc : compWidths Φ₁ Φ₂ i.castSucc = d' + d' :=
        compWidths_mid_fin Φ₁ Φ₂ i.castSucc (by simp [h3])
      have hr : compWidths Φ₁ Φ₂ i.succ = Φ₂.widths ⟨1, by omega⟩ :=
        (compWidths_gt_fin Φ₁ Φ₂ i.succ (by simp [h3])).trans
          (congrArg Φ₂.widths (Fin.ext (by simp [h3])))
      match finSumFinEquiv.symm (c.cast hc) with
      | Sum.inl k => Φ₂.weights ⟨0, Nat.succ_pos _⟩ (r.cast hr) (k.cast Φ₂.h0.symm)
      | Sum.inr k => -(Φ₂.weights ⟨0, Nat.succ_pos _⟩ (r.cast hr) (k.cast Φ₂.h0.symm))
    else
      have hc : compWidths Φ₁ Φ₂ i.castSucc = Φ₂.widths ⟨i.1 - (Φ₁.depthMinusOne + 1), by omega⟩ :=
        (compWidths_gt_fin Φ₁ Φ₂ i.castSucc (by simp; omega)).trans rfl
      have hr : compWidths Φ₁ Φ₂ i.succ =
          Φ₂.widths (⟨i.1 - (Φ₁.depthMinusOne + 1), by omega⟩ : Fin (Φ₂.depthMinusOne + 1)).succ :=
        (compWidths_gt_fin Φ₁ Φ₂ i.succ (by simp; omega)).trans
          (congrArg Φ₂.widths (Fin.ext (by simp; omega)))
      Φ₂.weights ⟨i.1 - (Φ₁.depthMinusOne + 1), by omega⟩ (r.cast hr) (c.cast hc)

/-- Layer bias vectors of the composed ReLU network `reluComp Φ₁ Φ₂`. -/
def compBias {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (i : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2)) : Fin (compWidths Φ₁ Φ₂ i.succ) → ℝ :=
  fun r ↦
    if h1 : i.1 < Φ₁.depthMinusOne then
      Φ₁.biases ⟨i.1, by omega⟩ (r.cast (compWidths_le_fin Φ₁ Φ₂ i.succ (by simp [h1])))
    else if h2 : i.1 = Φ₁.depthMinusOne then
      match finSumFinEquiv.symm (r.cast (compWidths_mid_fin Φ₁ Φ₂ i.succ (by simp [h2]))) with
      | Sum.inl k => Φ₁.biases (Fin.last Φ₁.depthMinusOne) (k.cast Φ₁.hlast.symm)
      | Sum.inr k => -(Φ₁.biases (Fin.last Φ₁.depthMinusOne) (k.cast Φ₁.hlast.symm))
    else if h3 : i.1 = Φ₁.depthMinusOne + 1 then
      Φ₂.biases ⟨0, Nat.succ_pos _⟩ (r.cast ((compWidths_gt_fin Φ₁ Φ₂ i.succ (by
        simp [h3])).trans (congrArg Φ₂.widths (Fin.ext (by simp [h3])))))
    else
      Φ₂.biases ⟨i.1 - (Φ₁.depthMinusOne + 1), by omega⟩ (r.cast
        ((compWidths_gt_fin Φ₁ Φ₂ i.succ (by simp; omega)).trans
          (congrArg Φ₂.widths (Fin.ext (by simp; omega)))))

private lemma compWeight_lt {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (i : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2)) (hi : i.1 < Φ₁.depthMinusOne)
    (hc : compWidths Φ₁ Φ₂ i.castSucc = Φ₁.widths ⟨i.1, by omega⟩)
    (hr : compWidths Φ₁ Φ₂ i.succ = Φ₁.widths ⟨i.1 + 1, by omega⟩)
    (r : Fin (compWidths Φ₁ Φ₂ i.succ)) (c : Fin (compWidths Φ₁ Φ₂ i.castSucc)) :
    compWeight Φ₁ Φ₂ i r c = Φ₁.weights ⟨i.1, by omega⟩ (r.cast hr) (c.cast hc) := by
  dsimp [compWeight]; split_ifs; rfl

private lemma compWeight_mid1 {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (i : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2)) (hi : i.1 = Φ₁.depthMinusOne)
    (hc : compWidths Φ₁ Φ₂ i.castSucc =
      Φ₁.widths (⟨Φ₁.depthMinusOne, Nat.lt_succ_self _⟩ : Fin Φ₁.depth).castSucc)
    (hr : compWidths Φ₁ Φ₂ i.succ = d' + d')
    (hlast : Φ₁.widths (⟨Φ₁.depthMinusOne, Nat.lt_succ_self _⟩ : Fin Φ₁.depth).succ = d')
    (r : Fin (compWidths Φ₁ Φ₂ i.succ)) (c : Fin (compWidths Φ₁ Φ₂ i.castSucc)) :
    compWeight Φ₁ Φ₂ i r c =
      match finSumFinEquiv.symm (r.cast hr) with
      | Sum.inl k =>
          Φ₁.weights ⟨Φ₁.depthMinusOne, Nat.lt_succ_self _⟩ (k.cast hlast.symm) (c.cast hc)
      | Sum.inr k =>
          -(Φ₁.weights ⟨Φ₁.depthMinusOne, Nat.lt_succ_self _⟩ (k.cast hlast.symm) (c.cast hc)) := by
  dsimp [compWeight]; split_ifs <;> first | omega | rfl

private lemma compWeight_mid2 {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (i : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2)) (hi : i.1 = Φ₁.depthMinusOne + 1)
    (hc : compWidths Φ₁ Φ₂ i.castSucc = d' + d')
    (hr : compWidths Φ₁ Φ₂ i.succ = Φ₂.widths ⟨1, by omega⟩)
    (r : Fin (compWidths Φ₁ Φ₂ i.succ)) (c : Fin (compWidths Φ₁ Φ₂ i.castSucc)) :
    compWeight Φ₁ Φ₂ i r c =
      match finSumFinEquiv.symm (c.cast hc) with
      | Sum.inl k => Φ₂.weights ⟨0, Nat.succ_pos _⟩ (r.cast hr) (k.cast Φ₂.h0.symm)
      | Sum.inr k => -(Φ₂.weights ⟨0, Nat.succ_pos _⟩ (r.cast hr) (k.cast Φ₂.h0.symm)) := by
  dsimp [compWeight]; split_ifs <;> first | omega | rfl

private lemma compWeight_gt {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (i : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2)) (hi : Φ₁.depthMinusOne + 1 < i.1)
    (hc : compWidths Φ₁ Φ₂ i.castSucc = Φ₂.widths ⟨i.1 - (Φ₁.depthMinusOne + 1), by omega⟩)
    (hr : compWidths Φ₁ Φ₂ i.succ =
      Φ₂.widths (⟨i.1 - (Φ₁.depthMinusOne + 1), by omega⟩ : Fin (Φ₂.depthMinusOne + 1)).succ)
    (r : Fin (compWidths Φ₁ Φ₂ i.succ)) (c : Fin (compWidths Φ₁ Φ₂ i.castSucc)) :
    compWeight Φ₁ Φ₂ i r c =
      Φ₂.weights ⟨i.1 - (Φ₁.depthMinusOne + 1), by omega⟩ (r.cast hr) (c.cast hc) := by
  dsimp [compWeight]; split_ifs <;> first | omega | rfl

private lemma compBias_lt {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (i : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2)) (hi : i.1 < Φ₁.depthMinusOne)
    (hr : compWidths Φ₁ Φ₂ i.succ = Φ₁.widths ⟨i.1 + 1, by omega⟩)
    (r : Fin (compWidths Φ₁ Φ₂ i.succ)) :
    compBias Φ₁ Φ₂ i r = Φ₁.biases ⟨i.1, by omega⟩ (r.cast hr) := by
  dsimp [compBias]; split_ifs; rfl

private lemma compBias_mid1 {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (i : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2)) (hi : i.1 = Φ₁.depthMinusOne)
    (hr : compWidths Φ₁ Φ₂ i.succ = d' + d')
    (hlast : Φ₁.widths (⟨Φ₁.depthMinusOne, Nat.lt_succ_self _⟩ : Fin Φ₁.depth).succ = d')
    (r : Fin (compWidths Φ₁ Φ₂ i.succ)) :
    compBias Φ₁ Φ₂ i r =
      match finSumFinEquiv.symm (r.cast hr) with
      | Sum.inl k => Φ₁.biases ⟨Φ₁.depthMinusOne, Nat.lt_succ_self _⟩ (k.cast hlast.symm)
      | Sum.inr k => -(Φ₁.biases ⟨Φ₁.depthMinusOne, Nat.lt_succ_self _⟩ (k.cast hlast.symm)) := by
  dsimp [compBias]; split_ifs <;> first | omega | rfl

private lemma compBias_mid2 {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (i : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2)) (hi : i.1 = Φ₁.depthMinusOne + 1)
    (hr : compWidths Φ₁ Φ₂ i.succ = Φ₂.widths ⟨1, by omega⟩)
    (r : Fin (compWidths Φ₁ Φ₂ i.succ)) :
    compBias Φ₁ Φ₂ i r = Φ₂.biases ⟨0, Nat.succ_pos _⟩ (r.cast hr) := by
  dsimp [compBias]; split_ifs <;> first | omega | rfl

private lemma compBias_gt {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (i : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2)) (hi : Φ₁.depthMinusOne + 1 < i.1)
    (hr : compWidths Φ₁ Φ₂ i.succ =
      Φ₂.widths (⟨i.1 - (Φ₁.depthMinusOne + 1), by omega⟩ : Fin (Φ₂.depthMinusOne + 1)).succ)
    (r : Fin (compWidths Φ₁ Φ₂ i.succ)) :
    compBias Φ₁ Φ₂ i r = Φ₂.biases ⟨i.1 - (Φ₁.depthMinusOne + 1), by omega⟩ (r.cast hr) := by
  dsimp [compBias]; split_ifs <;> first | omega | rfl

/-- Composition `reluComp Φ₁ Φ₂` of two ReLU networks (`lem:ReLUcomp`), splicing the output of
`Φ₁` into `Φ₂` via `y = ReLU(y) - ReLU(-y)`. -/
def reluComp {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'') :
    NeuralNet d d'' where
  depthMinusOne := Φ₁.depthMinusOne + Φ₂.depthMinusOne + 1
  widths := compWidths Φ₁ Φ₂
  h0 := by simp [compWidths, Φ₁.h0]
  hlast := by
    simp only [compWidths, Fin.val_last]
    split_ifs with h1 h2
    · omega
    · omega
    · rw [show (⟨Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2 - (Φ₁.depthMinusOne + 1), by omega⟩ :
          Fin (Φ₂.depthMinusOne + 2)) = Fin.last (Φ₂.depthMinusOne + 1) from Fin.ext (by
            dsimp; omega), Φ₂.hlast]
  weights := compWeight Φ₁ Φ₂
  biases := compBias Φ₁ Φ₂

@[simp] theorem reluComp_depth {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'') :
    (reluComp Φ₁ Φ₂).depth = Φ₁.depth + Φ₂.depth := by
  change (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 1) + 1 =
    (Φ₁.depthMinusOne + 1) + (Φ₂.depthMinusOne + 1); omega

theorem reluComp_weightBound_le {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'') :
    (reluComp Φ₁ Φ₂).weightBound ≤ max Φ₁.weightBound Φ₂.weightBound := by
  have hB : 0 ≤ max Φ₁.weightBound Φ₂.weightBound :=
    le_trans Φ₁.weightBound_nonneg (le_max_left _ _)
  have hw : ∀ (i : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2))
      (r : Fin (compWidths Φ₁ Φ₂ i.succ)) (c : Fin (compWidths Φ₁ Φ₂ i.castSucc)),
      |compWeight Φ₁ Φ₂ i r c| ≤ max Φ₁.weightBound Φ₂.weightBound := by
    intro i r c
    by_cases h1 : i.1 < Φ₁.depthMinusOne
    · rw [compWeight_lt Φ₁ Φ₂ i h1 (compWidths_le_fin _ _ _ (by simp [h1.le]))
        (compWidths_le_fin _ _ _ (by simp [h1]))]
      exact (Φ₁.abs_weight_le_weightBound _ _ _).trans (le_max_left _ _)
    · by_cases h2 : i.1 = Φ₁.depthMinusOne
      · rw [compWeight_mid1 Φ₁ Φ₂ i h2
          ((compWidths_le_fin _ _ _ (by simp [h2])).trans (congrArg Φ₁.widths (Fin.ext (by
            simp [h2])))) (compWidths_mid_fin _ _ _ (by simp [h2])) Φ₁.hlast]
        split <;> [skip; rw [abs_neg]] <;>
          exact (Φ₁.abs_weight_le_weightBound _ _ _).trans (le_max_left _ _)
      · by_cases h3 : i.1 = Φ₁.depthMinusOne + 1
        · rw [compWeight_mid2 Φ₁ Φ₂ i h3 (compWidths_mid_fin _ _ _ (by simp [h3]))
            ((compWidths_gt_fin _ _ _ (by simp [h3])).trans
              (congrArg Φ₂.widths (Fin.ext (by simp [h3]))))]
          split <;> [skip; rw [abs_neg]] <;>
            exact (Φ₂.abs_weight_le_weightBound _ _ _).trans (le_max_right _ _)
        · have hgt : Φ₁.depthMinusOne + 1 < i.1 := by omega
          rw [compWeight_gt Φ₁ Φ₂ i hgt (compWidths_gt_fin _ _ _ (by simp; omega))
            ((compWidths_gt_fin _ _ _ (by simp; omega)).trans
              (congrArg Φ₂.widths (Fin.ext (by simp; omega))))]
          exact (Φ₂.abs_weight_le_weightBound _ _ _).trans (le_max_right _ _)
  have hb : ∀ (i : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2))
      (r : Fin (compWidths Φ₁ Φ₂ i.succ)),
      |compBias Φ₁ Φ₂ i r| ≤ max Φ₁.weightBound Φ₂.weightBound := by
    intro i r
    by_cases h1 : i.1 < Φ₁.depthMinusOne
    · rw [compBias_lt Φ₁ Φ₂ i h1 (compWidths_le_fin _ _ _ (by simp [h1]))]
      exact (Φ₁.abs_bias_le_weightBound _ _).trans (le_max_left _ _)
    · by_cases h2 : i.1 = Φ₁.depthMinusOne
      · rw [compBias_mid1 Φ₁ Φ₂ i h2 (compWidths_mid_fin _ _ _ (by simp [h2])) Φ₁.hlast]
        split <;> [skip; rw [abs_neg]] <;>
          exact (Φ₁.abs_bias_le_weightBound _ _).trans (le_max_left _ _)
      · by_cases h3 : i.1 = Φ₁.depthMinusOne + 1
        · rw [compBias_mid2 Φ₁ Φ₂ i h3 ((compWidths_gt_fin _ _ _ (by simp [h3])).trans
            (congrArg Φ₂.widths (Fin.ext (by simp [h3]))))]
          exact (Φ₂.abs_bias_le_weightBound _ _).trans (le_max_right _ _)
        · have hgt : Φ₁.depthMinusOne + 1 < i.1 := by omega
          rw [compBias_gt Φ₁ Φ₂ i hgt ((compWidths_gt_fin _ _ _ (by simp; omega)).trans
            (congrArg Φ₂.widths (Fin.ext (by simp; omega))))]
          exact (Φ₂.abs_bias_le_weightBound _ _).trans (le_max_right _ _)
  exact ((reluComp Φ₁ Φ₂).weightBound_le_iff hB).mpr ⟨hw, hb⟩

@[simp] theorem reluComp_weightBound {d d' d'' : ℕ}
    (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'') :
    (reluComp Φ₁ Φ₂).weightBound = max Φ₁.weightBound Φ₂.weightBound := by
  let Ψ := reluComp Φ₁ Φ₂
  have hW : ∀ (i' : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2))
      (r' : Fin (compWidths Φ₁ Φ₂ i'.succ)) (c' : Fin (compWidths Φ₁ Φ₂ i'.castSucc)),
      |compWeight Φ₁ Φ₂ i' r' c'| ≤ Ψ.weightBound := fun i' r' c' ↦
    Ψ.abs_weight_le_weightBound i' r' c'
  have hB : ∀ (i' : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2))
      (r' : Fin (compWidths Φ₁ Φ₂ i'.succ)),
      |compBias Φ₁ Φ₂ i' r'| ≤ Ψ.weightBound := fun i' r' ↦
    Ψ.abs_bias_le_weightBound i' r'
  refine le_antisymm (reluComp_weightBound_le Φ₁ Φ₂) (max_le ?_ ?_)
  · refine (Φ₁.weightBound_le_iff Ψ.weightBound_nonneg).mpr ⟨fun ⟨iv, hiv⟩ j k ↦ ?_,
        fun ⟨iv, hiv⟩ j ↦ ?_⟩
    · by_cases hi : iv < Φ₁.depthMinusOne
      · let i' : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2) := ⟨iv, by omega⟩
        have hc : compWidths Φ₁ Φ₂ i'.castSucc = Φ₁.widths ⟨iv, by omega⟩ :=
          compWidths_le_fin Φ₁ Φ₂ i'.castSucc (by simp [i', hi.le])
        have hr : compWidths Φ₁ Φ₂ i'.succ = Φ₁.widths ⟨iv + 1, by omega⟩ :=
          compWidths_le_fin Φ₁ Φ₂ i'.succ (by simp [i', hi])
        let r' : Fin (compWidths Φ₁ Φ₂ i'.succ) := j.cast hr.symm
        let c' : Fin (compWidths Φ₁ Φ₂ i'.castSucc) := k.cast hc.symm
        have hcw := compWeight_lt Φ₁ Φ₂ i' hi hc hr r' c'
        rw [show Φ₁.weights ⟨iv, hiv⟩ j k = compWeight Φ₁ Φ₂ i' r' c' from
          (congrArg₂ (Φ₁.weights ⟨iv, hiv⟩) (Fin.ext rfl) (Fin.ext rfl)).trans hcw.symm]
        exact hW i' r' c'
      · have hiv_eq : iv = Φ₁.depthMinusOne := by omega
        subst hiv_eq
        let i' : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2) := ⟨Φ₁.depthMinusOne, by omega⟩
        have hc : compWidths Φ₁ Φ₂ i'.castSucc =
            Φ₁.widths (⟨Φ₁.depthMinusOne, Nat.lt_succ_self _⟩ : Fin Φ₁.depth).castSucc :=
          (compWidths_le_fin Φ₁ Φ₂ i'.castSucc (by simp [i'])).trans
            (congrArg Φ₁.widths (Fin.ext rfl))
        have hr : compWidths Φ₁ Φ₂ i'.succ = d' + d' :=
          compWidths_mid_fin Φ₁ Φ₂ i'.succ (by simp [i'])
        let r' : Fin (compWidths Φ₁ Φ₂ i'.succ) :=
          (finSumFinEquiv (Sum.inl (j.cast Φ₁.hlast))).cast hr.symm
        let c' : Fin (compWidths Φ₁ Φ₂ i'.castSucc) := k.cast hc.symm
        have hcw := compWeight_mid1 Φ₁ Φ₂ i' rfl hc hr Φ₁.hlast r' c'
        rw [show r'.cast hr = finSumFinEquiv (Sum.inl (j.cast Φ₁.hlast)) from Fin.ext rfl,
          Equiv.symm_apply_apply] at hcw
        rw [show Φ₁.weights ⟨Φ₁.depthMinusOne, hiv⟩ j k = compWeight Φ₁ Φ₂ i' r' c' from
          (congrArg₂ (Φ₁.weights ⟨Φ₁.depthMinusOne, hiv⟩) (Fin.ext rfl) (Fin.ext rfl)).trans
            hcw.symm]
        exact hW i' r' c'
    · by_cases hi : iv < Φ₁.depthMinusOne
      · let i' : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2) := ⟨iv, by omega⟩
        have hr : compWidths Φ₁ Φ₂ i'.succ = Φ₁.widths ⟨iv + 1, by omega⟩ :=
          compWidths_le_fin Φ₁ Φ₂ i'.succ (by simp [i', hi])
        let r' : Fin (compWidths Φ₁ Φ₂ i'.succ) := j.cast hr.symm
        have hcb := compBias_lt Φ₁ Φ₂ i' hi hr r'
        rw [show Φ₁.biases ⟨iv, hiv⟩ j = compBias Φ₁ Φ₂ i' r' from
          (congrArg (Φ₁.biases ⟨iv, hiv⟩) (Fin.ext rfl)).trans hcb.symm]
        exact hB i' r'
      · have hiv_eq : iv = Φ₁.depthMinusOne := by omega
        subst hiv_eq
        let i' : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2) := ⟨Φ₁.depthMinusOne, by omega⟩
        have hr : compWidths Φ₁ Φ₂ i'.succ = d' + d' :=
          compWidths_mid_fin Φ₁ Φ₂ i'.succ (by simp [i'])
        let r' : Fin (compWidths Φ₁ Φ₂ i'.succ) :=
          (finSumFinEquiv (Sum.inl (j.cast Φ₁.hlast))).cast hr.symm
        have hcb := compBias_mid1 Φ₁ Φ₂ i' rfl hr Φ₁.hlast r'
        rw [show r'.cast hr = finSumFinEquiv (Sum.inl (j.cast Φ₁.hlast)) from Fin.ext rfl,
          Equiv.symm_apply_apply] at hcb
        rw [show Φ₁.biases ⟨Φ₁.depthMinusOne, hiv⟩ j = compBias Φ₁ Φ₂ i' r' from
          (congrArg (Φ₁.biases ⟨Φ₁.depthMinusOne, hiv⟩) (Fin.ext rfl)).trans hcb.symm]
        exact hB i' r'
  · refine (Φ₂.weightBound_le_iff Ψ.weightBound_nonneg).mpr ⟨fun ⟨iv, hiv⟩ j k ↦ ?_,
        fun ⟨iv, hiv⟩ j ↦ ?_⟩
    · by_cases hi : iv = 0
      · subst hi
        let i' : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2) := ⟨Φ₁.depthMinusOne + 1, by omega⟩
        have hc := compWidths_mid_fin Φ₁ Φ₂ i'.castSucc (by simp [i'])
        have hr : compWidths Φ₁ Φ₂ i'.succ = Φ₂.widths ⟨1, by omega⟩ :=
          (compWidths_gt_fin Φ₁ Φ₂ i'.succ (by simp [i'])).trans
            (congrArg Φ₂.widths (Fin.ext (by simp [i'])))
        let r' : Fin (compWidths Φ₁ Φ₂ i'.succ) := j.cast hr.symm
        let c' : Fin (compWidths Φ₁ Φ₂ i'.castSucc) :=
          (finSumFinEquiv (Sum.inl (k.cast Φ₂.h0))).cast hc.symm
        have hcw := compWeight_mid2 Φ₁ Φ₂ i' rfl hc hr r' c'
        rw [show c'.cast hc = finSumFinEquiv (Sum.inl (k.cast Φ₂.h0)) from Fin.ext rfl,
          Equiv.symm_apply_apply] at hcw
        rw [show Φ₂.weights ⟨0, hiv⟩ j k = compWeight Φ₁ Φ₂ i' r' c' from
          (congrArg₂ (Φ₂.weights ⟨0, hiv⟩) (Fin.ext rfl) (Fin.ext rfl)).trans hcw.symm]
        exact hW i' r' c'
      · let i' : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2) :=
          ⟨Φ₁.depthMinusOne + 1 + iv, by omega⟩
        have hgt : Φ₁.depthMinusOne + 1 < i'.1 := by dsimp [i']; omega
        have hc := compWidths_gt_fin Φ₁ Φ₂ i'.castSucc (by simp [i']; omega)
        have hr : compWidths Φ₁ Φ₂ i'.succ = Φ₂.widths (⟨i'.1 - (Φ₁.depthMinusOne + 1),
              by dsimp [i']; omega⟩ : Fin (Φ₂.depthMinusOne + 1)).succ :=
          (compWidths_gt_fin Φ₁ Φ₂ i'.succ (by simp [i'])).trans
            (congrArg Φ₂.widths (Fin.ext (by simp [i']; omega)))
        have hi_eq : (⟨i'.1 - (Φ₁.depthMinusOne + 1), by dsimp [i']; omega⟩ :
            Fin (Φ₂.depthMinusOne + 1)) = ⟨iv, hiv⟩ := Fin.ext (by dsimp [i']; omega)
        let r' : Fin (compWidths Φ₁ Φ₂ i'.succ) :=
          j.cast (hr.trans (congrArg Φ₂.widths (congrArg Fin.succ hi_eq))).symm
        let c' : Fin (compWidths Φ₁ Φ₂ i'.castSucc) :=
          k.cast (hc.trans (congrArg Φ₂.widths (congrArg Fin.castSucc hi_eq))).symm
        have hcw := compWeight_gt Φ₁ Φ₂ i' hgt hc hr r' c'
        have hcongr : ∀ a (ha : a = (⟨iv, hiv⟩ : Fin (Φ₂.depthMinusOne + 1)))
            (rj : Fin (Φ₂.widths a.succ)) (rk : Fin (Φ₂.widths a.castSucc)),
            rj.1 = j.1 → rk.1 = k.1 → Φ₂.weights a rj rk = Φ₂.weights ⟨iv, hiv⟩ j k := by
          rintro a rfl _ _ hr1 hk1; exact congrArg₂ _ (Fin.ext hr1) (Fin.ext hk1)
        rw [← hcongr _ hi_eq (r'.cast hr) (c'.cast hc) rfl rfl, ← hcw]; exact hW i' r' c'
    · by_cases hi : iv = 0
      · subst hi
        let i' : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2) := ⟨Φ₁.depthMinusOne + 1, by omega⟩
        have hr : compWidths Φ₁ Φ₂ i'.succ = Φ₂.widths ⟨1, by omega⟩ :=
          (compWidths_gt_fin Φ₁ Φ₂ i'.succ (by simp [i'])).trans
            (congrArg Φ₂.widths (Fin.ext (by simp [i'])))
        let r' : Fin (compWidths Φ₁ Φ₂ i'.succ) := j.cast hr.symm
        have hcb := compBias_mid2 Φ₁ Φ₂ i' rfl hr r'
        rw [show Φ₂.biases ⟨0, hiv⟩ j = compBias Φ₁ Φ₂ i' r' from
          (congrArg (Φ₂.biases ⟨0, hiv⟩) (Fin.ext rfl)).trans hcb.symm]
        exact hB i' r'
      · let i' : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2) :=
          ⟨Φ₁.depthMinusOne + 1 + iv, by omega⟩
        have hgt : Φ₁.depthMinusOne + 1 < i'.1 := by dsimp [i']; omega
        have hr : compWidths Φ₁ Φ₂ i'.succ = Φ₂.widths (⟨i'.1 - (Φ₁.depthMinusOne + 1),
              by dsimp [i']; omega⟩ : Fin (Φ₂.depthMinusOne + 1)).succ :=
          (compWidths_gt_fin Φ₁ Φ₂ i'.succ (by simp [i'])).trans
            (congrArg Φ₂.widths (Fin.ext (by simp [i']; omega)))
        have hi_eq : (⟨i'.1 - (Φ₁.depthMinusOne + 1), by dsimp [i']; omega⟩ :
            Fin (Φ₂.depthMinusOne + 1)) = ⟨iv, hiv⟩ := Fin.ext (by dsimp [i']; omega)
        let r' : Fin (compWidths Φ₁ Φ₂ i'.succ) :=
          j.cast (hr.trans (congrArg Φ₂.widths (congrArg Fin.succ hi_eq))).symm
        have hcb := compBias_gt Φ₁ Φ₂ i' hgt hr r'
        have hcongr : ∀ a (ha : a = (⟨iv, hiv⟩ : Fin (Φ₂.depthMinusOne + 1)))
            (rj : Fin (Φ₂.widths a.succ)),
            rj.1 = j.1 → Φ₂.biases a rj = Φ₂.biases ⟨iv, hiv⟩ j := by
          rintro a rfl _ hr1; exact congrArg _ (Fin.ext hr1)
        rw [← hcongr _ hi_eq (r'.cast hr) rfl, ← hcb]; exact hB i' r'

private lemma nonZeroMatrixCount_cast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ)
    (h : ∀ r c, B r c = A (r.cast hm.symm) (c.cast hn.symm)) :
    NeuralNet.nonZeroMatrixCount B = NeuralNet.nonZeroMatrixCount A := by
  subst hm; subst hn; exact congrArg _ (Matrix.ext h)

private lemma nonZeroVecCount_cast {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (a : Fin m₁ → ℝ) (b : Fin m₂ → ℝ) (h : ∀ r, b r = a (r.cast hm.symm)) :
    NeuralNet.nonZeroVecCount b = NeuralNet.nonZeroVecCount a := by
  subst hm; exact congrArg _ (funext h)

private lemma card_filter_pm_le {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) [DecidablePred P] (Q : β → Prop) [DecidablePred Q]
    (fL fR : α → β) (h : ∀ b, Q b → ∃ a, P a ∧ (b = fL a ∨ b = fR a)) :
    (Finset.univ.filter Q).card ≤ 2 * (Finset.univ.filter P).card := by
  classical
  let S := Finset.univ.filter P
  have hsub : Finset.univ.filter Q ⊆ S.image fL ∪ S.image fR := by
    intro b hb; obtain ⟨a, ha, rfl | rfl⟩ := h b (Finset.mem_filter.mp hb).2
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ha⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ha⟩))
  calc (Finset.univ.filter Q).card ≤ (S.image fL ∪ S.image fR).card := Finset.card_le_card hsub
    _ ≤ (S.image fL).card + (S.image fR).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (Finset.univ.filter P).card := by dsimp [S]; ring

private lemma nonZeroMatrixCount_pm_rows {m₁ m₂ n : ℕ} (hm : m₁ = m₂ + m₂)
    (A : Matrix (Fin m₂) (Fin n) ℝ) (B : Matrix (Fin m₁) (Fin n) ℝ)
    (h : ∀ r c, B r c = match finSumFinEquiv.symm (r.cast hm) with
      | Sum.inl k => A k c | Sum.inr k => -(A k c)) :
    NeuralNet.nonZeroMatrixCount B ≤ 2 * NeuralNet.nonZeroMatrixCount A := by
  refine card_filter_pm_le (fun p : Fin m₂ × Fin n ↦ A p.1 p.2 ≠ 0)
    (fun p : Fin m₁ × Fin n ↦ B p.1 p.2 ≠ 0)
    (fun p ↦ ((finSumFinEquiv (Sum.inl p.1)).cast hm.symm, p.2))
    (fun p ↦ ((finSumFinEquiv (Sum.inr p.1)).cast hm.symm, p.2)) fun ⟨r, c⟩ hne ↦ ?_
  rw [h r c] at hne
  rcases hs : finSumFinEquiv.symm (r.cast hm) with k | k
  · rw [hs] at hne
    have hkr : finSumFinEquiv (Sum.inl k) = r.cast hm := by rw [← hs, Equiv.apply_symm_apply]
    exact ⟨(k, c), hne,
      Or.inl (Prod.ext (Fin.ext (by simpa using (congrArg Fin.val hkr).symm)) rfl)⟩
  · rw [hs, neg_ne_zero] at hne
    have hkr : finSumFinEquiv (Sum.inr k) = r.cast hm := by rw [← hs, Equiv.apply_symm_apply]
    exact ⟨(k, c), hne,
      Or.inr (Prod.ext (Fin.ext (by simpa using (congrArg Fin.val hkr).symm)) rfl)⟩

private lemma nonZeroVecCount_pm {m₁ m₂ : ℕ} (hm : m₁ = m₂ + m₂)
    (a : Fin m₂ → ℝ) (b : Fin m₁ → ℝ)
    (h : ∀ r, b r = match finSumFinEquiv.symm (r.cast hm) with
      | Sum.inl k => a k | Sum.inr k => -(a k)) :
    NeuralNet.nonZeroVecCount b ≤ 2 * NeuralNet.nonZeroVecCount a := by
  refine card_filter_pm_le (fun k : Fin m₂ ↦ a k ≠ 0) (fun r : Fin m₁ ↦ b r ≠ 0)
    (fun k ↦ (finSumFinEquiv (Sum.inl k)).cast hm.symm)
    (fun k ↦ (finSumFinEquiv (Sum.inr k)).cast hm.symm) fun r hne ↦ ?_
  rw [h r] at hne
  rcases hs : finSumFinEquiv.symm (r.cast hm) with k | k
  · rw [hs] at hne
    have hkr : finSumFinEquiv (Sum.inl k) = r.cast hm := by rw [← hs, Equiv.apply_symm_apply]
    exact ⟨k, hne, Or.inl (Fin.ext (by simpa using (congrArg Fin.val hkr).symm))⟩
  · rw [hs, neg_ne_zero] at hne
    have hkr : finSumFinEquiv (Sum.inr k) = r.cast hm := by rw [← hs, Equiv.apply_symm_apply]
    exact ⟨k, hne, Or.inr (Fin.ext (by simpa using (congrArg Fin.val hkr).symm))⟩

private lemma nonZeroMatrixCount_pm_cols {m n₁ n₂ : ℕ} (hn : n₁ = n₂ + n₂)
    (A : Matrix (Fin m) (Fin n₂) ℝ) (B : Matrix (Fin m) (Fin n₁) ℝ)
    (h : ∀ r c, B r c = match finSumFinEquiv.symm (c.cast hn) with
      | Sum.inl k => A r k | Sum.inr k => -(A r k)) :
    NeuralNet.nonZeroMatrixCount B ≤ 2 * NeuralNet.nonZeroMatrixCount A := by
  refine card_filter_pm_le (fun p : Fin m × Fin n₂ ↦ A p.1 p.2 ≠ 0)
    (fun p : Fin m × Fin n₁ ↦ B p.1 p.2 ≠ 0)
    (fun p ↦ (p.1, (finSumFinEquiv (Sum.inl p.2)).cast hn.symm))
    (fun p ↦ (p.1, (finSumFinEquiv (Sum.inr p.2)).cast hn.symm)) fun ⟨r, c⟩ hne ↦ ?_
  rw [h r c] at hne
  rcases hs : finSumFinEquiv.symm (c.cast hn) with k | k
  · rw [hs] at hne
    have hkc : finSumFinEquiv (Sum.inl k) = c.cast hn := by rw [← hs, Equiv.apply_symm_apply]
    exact ⟨(r, k), hne,
      Or.inl (Prod.ext rfl (Fin.ext (by simpa using (congrArg Fin.val hkc).symm)))⟩
  · rw [hs, neg_ne_zero] at hne
    have hkc : finSumFinEquiv (Sum.inr k) = c.cast hn := by rw [← hs, Equiv.apply_symm_apply]
    exact ⟨(r, k), hne,
      Or.inr (Prod.ext rfl (Fin.ext (by simpa using (congrArg Fin.val hkc).symm)))⟩

private lemma compWidths_le {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    {k : ℕ} (hk : k ≤ Φ₁.depthMinusOne) (hbound : k < Φ₁.depthMinusOne + Φ₂.depthMinusOne + 3) :
    compWidths Φ₁ Φ₂ ⟨k, hbound⟩ = Φ₁.widths ⟨k, by omega⟩ := by
  simp [compWidths, hk]

private lemma compWidths_mid {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (hbound : Φ₁.depthMinusOne + 1 < Φ₁.depthMinusOne + Φ₂.depthMinusOne + 3) :
    compWidths Φ₁ Φ₂ ⟨Φ₁.depthMinusOne + 1, hbound⟩ = d' + d' := by
  simp [compWidths]

private lemma compWidths_add {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ Φ₂.depthMinusOne + 1)
    (hbound : Φ₁.depthMinusOne + 1 + j < Φ₁.depthMinusOne + Φ₂.depthMinusOne + 3) :
    compWidths Φ₁ Φ₂ ⟨Φ₁.depthMinusOne + 1 + j, hbound⟩ = Φ₂.widths ⟨j, by omega⟩ := by
  simp only [compWidths, show ¬ Φ₁.depthMinusOne + 1 + j ≤ Φ₁.depthMinusOne by omega, ↓reduceDIte,
    show Φ₁.depthMinusOne + 1 + j ≠ Φ₁.depthMinusOne + 1 by omega]
  exact congrArg Φ₂.widths (Fin.ext (by dsimp; omega))

theorem reluComp_connectivity_le {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'') :
    (reluComp Φ₁ Φ₂).connectivity ≤ 2 * Φ₁.connectivity + 2 * Φ₂.connectivity := by
  let Ψ := reluComp Φ₁ Φ₂
  have hΨd : Ψ.depth = Φ₁.depth + Φ₂.depth := reluComp_depth Φ₁ Φ₂
  have h1d : Φ₁.depth = Φ₁.depthMinusOne + 1 := rfl
  have hΨm : Ψ.depthMinusOne = Φ₁.depthMinusOne + Φ₂.depthMinusOne + 1 := rfl
  let cost : ∀ {a b : ℕ} (Φ : NeuralNet a b), Fin Φ.depth → ℕ :=
    fun Φ i ↦ NeuralNet.nonZeroMatrixCount (Φ.weights i) + NeuralNet.nonZeroVecCount (Φ.biases i)
  have hsum_split : Ψ.connectivity = (∑ i : Fin Φ₁.depth, cost Ψ ⟨i.1, by omega⟩) +
      (∑ j : Fin Φ₂.depth, cost Ψ ⟨Φ₁.depth + j.1, by omega⟩) := by
    rw [NeuralNet.connectivity_def]
    have hfin := Fin.sum_univ_add (a := Φ₁.depth) (b := Φ₂.depth)
      (f := fun i : Fin (Φ₁.depth + Φ₂.depth) ↦ cost Ψ ⟨i.1, by omega⟩)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hfin; rw [← hfin]
    refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by rw [← hΨd]; exact i.isLt⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b _ ↦ ⟨⟨b.1, by rw [hΨd]; exact b.isLt⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum_split]
  have h1 : (∑ i : Fin Φ₁.depth, cost Ψ ⟨i.1, by omega⟩) ≤ 2 * Φ₁.connectivity := by
    rw [NeuralNet.connectivity_def, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i.1 < Φ₁.depthMinusOne
    · have hw : NeuralNet.nonZeroMatrixCount (Ψ.weights ⟨i.1, by omega⟩) =
          NeuralNet.nonZeroMatrixCount (Φ₁.weights i) :=
        nonZeroMatrixCount_cast (compWidths_le Φ₁ Φ₂ hi (by omega)).symm
          (compWidths_le Φ₁ Φ₂ (Nat.le_of_lt hi) (by omega)).symm (Φ₁.weights i)
          (Ψ.weights ⟨i.1, by omega⟩) fun r c ↦ compWeight_lt Φ₁ Φ₂ ⟨i.1, by omega⟩ hi
            (compWidths_le Φ₁ Φ₂ (Nat.le_of_lt hi) (by omega))
            (compWidths_le Φ₁ Φ₂ hi (by omega)) r c
      have hb : NeuralNet.nonZeroVecCount (Ψ.biases ⟨i.1, by omega⟩) =
          NeuralNet.nonZeroVecCount (Φ₁.biases i) :=
        nonZeroVecCount_cast (compWidths_le Φ₁ Φ₂ hi (by omega)).symm (Φ₁.biases i)
          (Ψ.biases ⟨i.1, by omega⟩) fun r ↦
            compBias_lt Φ₁ Φ₂ ⟨i.1, by omega⟩ hi (compWidths_le Φ₁ Φ₂ hi (by omega)) r
      dsimp [cost]; rw [hw, hb]; omega
    · have hi_lt : i.1 < Φ₁.depthMinusOne + 1 := i.isLt
      have hi_eq : i = Fin.last Φ₁.depthMinusOne := Fin.ext (by dsimp [Fin.last]; omega)
      subst hi_eq
      have hhm := compWidths_mid Φ₁ Φ₂ (by omega)
      let iLast : Fin Φ₁.depth := ⟨Φ₁.depthMinusOne, Nat.lt_succ_self _⟩
      have hlast' : Φ₁.widths iLast.succ = d' := Φ₁.hlast
      have hc0 := compWidths_le Φ₁ Φ₂ le_rfl (by omega)
      have hw : NeuralNet.nonZeroMatrixCount (Ψ.weights ⟨Φ₁.depthMinusOne, by omega⟩) ≤
          2 * NeuralNet.nonZeroMatrixCount (Φ₁.weights iLast) := by
        let Wlast : Matrix (Fin d') (Fin (compWidths Φ₁ Φ₂ ⟨Φ₁.depthMinusOne, by omega⟩)) ℝ :=
          Matrix.of fun k c ↦ Φ₁.weights iLast (k.cast hlast'.symm) (c.cast hc0)
        rw [← nonZeroMatrixCount_cast hlast' hc0.symm (Φ₁.weights iLast) Wlast fun _ _ ↦ rfl]
        exact nonZeroMatrixCount_pm_rows hhm Wlast _ fun r c ↦
          compWeight_mid1 Φ₁ Φ₂ ⟨Φ₁.depthMinusOne, by omega⟩ rfl hc0 hhm hlast' r c
      have hb : NeuralNet.nonZeroVecCount (Ψ.biases ⟨Φ₁.depthMinusOne, by omega⟩) ≤
          2 * NeuralNet.nonZeroVecCount (Φ₁.biases iLast) := by
        let blast : Fin d' → ℝ := fun k ↦ Φ₁.biases iLast (k.cast hlast'.symm)
        rw [← nonZeroVecCount_cast hlast' (Φ₁.biases iLast) blast fun _ ↦ rfl]
        exact nonZeroVecCount_pm hhm blast _ fun r ↦
          compBias_mid1 Φ₁ Φ₂ ⟨Φ₁.depthMinusOne, by omega⟩ rfl hhm hlast' r
      dsimp [cost]; change _ + _ ≤ 2 * (NeuralNet.nonZeroMatrixCount (Φ₁.weights iLast) +
        NeuralNet.nonZeroVecCount (Φ₁.biases iLast)); omega
  have h2 : (∑ j : Fin Φ₂.depth, cost Ψ ⟨Φ₁.depth + j.1, by omega⟩) ≤ 2 * Φ₂.connectivity := by
    rw [NeuralNet.connectivity_def, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj0; subst hj_eq
      have hhn : compWidths Φ₁ Φ₂ ⟨Φ₁.depth, by omega⟩ = d' + d' := by
        simpa [h1d] using compWidths_mid Φ₁ Φ₂ (by omega)
      have hsucc1 : compWidths Φ₁ Φ₂ ⟨Φ₁.depth + 1, by omega⟩ = Φ₂.widths ⟨1, by omega⟩ := by
        simpa [h1d] using compWidths_add Φ₁ Φ₂ le_rfl (Nat.succ_pos _) (by omega)
      have hsucc1' : Φ₂.widths (⟨0, Nat.succ_pos _⟩ : Fin Φ₂.depth).succ =
          compWidths Φ₁ Φ₂ ⟨Φ₁.depth + 1, by omega⟩ := hsucc1.symm
      have hcast0' : Φ₂.widths (⟨0, Nat.succ_pos _⟩ : Fin Φ₂.depth).castSucc = d' := Φ₂.h0
      have hw : NeuralNet.nonZeroMatrixCount (Ψ.weights ⟨Φ₁.depth, by omega⟩) ≤
          2 * NeuralNet.nonZeroMatrixCount (Φ₂.weights ⟨0, Nat.succ_pos _⟩) := by
        let W0 : Matrix (Fin (compWidths Φ₁ Φ₂ ⟨Φ₁.depth + 1, by omega⟩)) (Fin d') ℝ :=
          Matrix.of fun r k ↦
            Φ₂.weights ⟨0, Nat.succ_pos _⟩ (r.cast hsucc1) (k.cast Φ₂.h0.symm)
        rw [← nonZeroMatrixCount_cast hsucc1' hcast0' (Φ₂.weights ⟨0, Nat.succ_pos _⟩) W0
          fun _ _ ↦ rfl]
        exact nonZeroMatrixCount_pm_cols hhn W0 _ fun r c ↦
          compWeight_mid2 Φ₁ Φ₂ ⟨Φ₁.depth, by omega⟩ h1d hhn hsucc1 r c
      have hb : NeuralNet.nonZeroVecCount (Ψ.biases ⟨Φ₁.depth, by omega⟩) =
          NeuralNet.nonZeroVecCount (Φ₂.biases ⟨0, Nat.succ_pos _⟩) :=
        nonZeroVecCount_cast hsucc1' (Φ₂.biases ⟨0, Nat.succ_pos _⟩)
          (Ψ.biases ⟨Φ₁.depth, by omega⟩) fun r ↦
            compBias_mid2 Φ₁ Φ₂ ⟨Φ₁.depth, by omega⟩ h1d hsucc1 r
      dsimp [cost]
      change _ + _ ≤ 2 * (NeuralNet.nonZeroMatrixCount (Φ₂.weights ⟨0, Nat.succ_pos _⟩) +
        NeuralNet.nonZeroVecCount (Φ₂.biases ⟨0, Nat.succ_pos _⟩))
      omega
    · rcases j with ⟨jv, hjv⟩; have hjv_pos : 1 ≤ jv := Nat.pos_of_ne_zero hj0
      have hj_lt : jv ≤ Φ₂.depthMinusOne := Nat.le_of_lt_succ hjv
      have hcw_row : Φ₂.widths (⟨jv, hjv⟩ : Fin (Φ₂.depthMinusOne + 1)).succ =
          compWidths Φ₁ Φ₂ ⟨Φ₁.depth + jv + 1, by omega⟩ := by
        have htmp := compWidths_add Φ₁ Φ₂ (j := jv + 1) (by omega) (by omega) (by omega)
        rw [show (⟨Φ₁.depth + jv + 1, by omega⟩ : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 3)) =
          ⟨Φ₁.depthMinusOne + 1 + (jv + 1), by omega⟩ from Fin.ext (by dsimp; omega), htmp]; rfl
      have hcw_col : Φ₂.widths (⟨jv, hjv⟩ : Fin (Φ₂.depthMinusOne + 1)).castSucc =
          compWidths Φ₁ Φ₂ ⟨Φ₁.depth + jv, by omega⟩ := by
        have htmp := compWidths_add Φ₁ Φ₂ (j := jv) hjv_pos (by omega) (by omega)
        rw [show (⟨Φ₁.depth + jv, by omega⟩ : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 3)) =
          ⟨Φ₁.depthMinusOne + 1 + jv, by omega⟩ from Fin.ext rfl, htmp]; rfl
      have hidx_sub : (⟨Φ₁.depth + jv - (Φ₁.depthMinusOne + 1), by omega⟩ :
          Fin (Φ₂.depthMinusOne + 1)) = ⟨jv, hjv⟩ := Fin.ext (by dsimp; omega)
      have hw : NeuralNet.nonZeroMatrixCount (Ψ.weights ⟨Φ₁.depth + jv, by omega⟩) =
          NeuralNet.nonZeroMatrixCount (Φ₂.weights ⟨jv, hjv⟩) := by
        refine nonZeroMatrixCount_cast hcw_row hcw_col (Φ₂.weights ⟨jv, hjv⟩)
          (Ψ.weights ⟨Φ₁.depth + jv, by omega⟩) fun r c ↦ ?_
        refine (compWeight_gt Φ₁ Φ₂ ⟨Φ₁.depth + jv, by omega⟩ (by dsimp; omega)
          (hcw_col.symm.trans (congrArg Φ₂.widths (congrArg Fin.castSucc hidx_sub.symm)))
          (hcw_row.symm.trans (congrArg Φ₂.widths (congrArg Fin.succ hidx_sub.symm))) r c).trans ?_
        have hcongr : ∀ (a : Fin (Φ₂.depthMinusOne + 1)) (ha : a = ⟨jv, hjv⟩)
            (hr1 : compWidths Φ₁ Φ₂ ⟨Φ₁.depth + jv + 1, by omega⟩ = Φ₂.widths a.succ)
            (hc1 : compWidths Φ₁ Φ₂ ⟨Φ₁.depth + jv, by omega⟩ = Φ₂.widths a.castSucc),
            Φ₂.weights a (r.cast hr1) (c.cast hc1) =
              Φ₂.weights ⟨jv, hjv⟩ (r.cast hcw_row.symm) (c.cast hcw_col.symm) := by
          rintro a rfl _ _; rfl
        exact hcongr _ hidx_sub _ _
      have hb : NeuralNet.nonZeroVecCount (Ψ.biases ⟨Φ₁.depth + jv, by omega⟩) =
          NeuralNet.nonZeroVecCount (Φ₂.biases ⟨jv, hjv⟩) := by
        refine nonZeroVecCount_cast hcw_row (Φ₂.biases ⟨jv, hjv⟩)
          (Ψ.biases ⟨Φ₁.depth + jv, by omega⟩) fun r ↦ ?_
        refine (compBias_gt Φ₁ Φ₂ ⟨Φ₁.depth + jv, by omega⟩ (by dsimp; omega)
          (hcw_row.symm.trans (congrArg Φ₂.widths (congrArg Fin.succ hidx_sub.symm))) r).trans ?_
        have hcongr : ∀ (a : Fin (Φ₂.depthMinusOne + 1)) (ha : a = ⟨jv, hjv⟩)
            (hr1 : compWidths Φ₁ Φ₂ ⟨Φ₁.depth + jv + 1, by omega⟩ = Φ₂.widths a.succ),
            Φ₂.biases a (r.cast hr1) = Φ₂.biases ⟨jv, hjv⟩ (r.cast hcw_row.symm) := by
          rintro a rfl _; rfl
        exact hcongr _ hidx_sub _
      dsimp [cost]; rw [hw, hb]; omega
  linarith

theorem reluComp_realize {d d' d'' : ℕ} (Φ₁ : NeuralNet d d') (Φ₂ : NeuralNet d' d'')
    (x : Fin d → ℝ) :
    (reluComp Φ₁ Φ₂).realize Real.relu x = Φ₂.realize Real.relu (Φ₁.realize Real.relu x) := by
  let Ψ := reluComp Φ₁ Φ₂
  have hΨd : Ψ.depth = Φ₁.depth + Φ₂.depth := reluComp_depth Φ₁ Φ₂
  have h1d : Φ₁.depth = Φ₁.depthMinusOne + 1 := rfl
  have h2d : Φ₂.depth = Φ₂.depthMinusOne + 1 := rfl
  have hΨm : Ψ.depthMinusOne = Φ₁.depthMinusOne + Φ₂.depthMinusOne + 1 := rfl
  have hΨd' : Ψ.depth = Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2 := rfl
  let xΨ : Fin ((Ψ.toMLPSpec Real.relu).width 0) → ℝ := x ∘ Fin.cast Ψ.h0
  let x₁ : Fin ((Φ₁.toMLPSpec Real.relu).width 0) → ℝ := x ∘ Fin.cast Φ₁.h0
  let y : Fin d' → ℝ := Φ₁.realize Real.relu x
  let y₂ : Fin ((Φ₂.toMLPSpec Real.relu).width 0) → ℝ := y ∘ Fin.cast Φ₂.h0
  have hprefix1 : ∀ (k : ℕ) (hk : k ≤ Φ₁.depthMinusOne) (r : Fin (Ψ.widths ⟨k, by omega⟩)),
      (Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu) xΨ ⟨k, by omega⟩ r =
        (Φ₁.toMLPSpec Real.relu).evalPrefix (Φ₁.toParameters Real.relu) x₁ ⟨k, by omega⟩
          (r.cast (compWidths_le Φ₁ Φ₂ hk (by omega))) := by
    intro k; induction k with
    | zero =>
      intro hk r
      exact (congrFun (MLPSpec.evalPrefix_zero (Ψ.toMLPSpec Real.relu)
        (Ψ.toParameters Real.relu) xΨ) r).trans (congrFun (MLPSpec.evalPrefix_zero
          (Φ₁.toMLPSpec Real.relu) (Φ₁.toParameters Real.relu) x₁)
            (r.cast (compWidths_le Φ₁ Φ₂ hk (by omega)))).symm
    | succ k ih =>
      intro hk r; have hk' : k ≤ Φ₁.depthMinusOne := Nat.le_of_succ_le hk
      rw [NeuralNet.evalPrefix_succ_at Ψ Real.relu xΨ k (by omega) r,
        NeuralNet.evalPrefix_succ_at Φ₁ Real.relu x₁ k (by omega)
          (r.cast (compWidths_le Φ₁ Φ₂ hk (by omega)))]
      have hactΨ : (Ψ.toMLPSpec Real.relu).layerActivation ⟨k, by omega⟩ = Real.relu :=
        (Ψ.toMLPSpec Real.relu).layerActivation_of_lt _ (by
          change k + 1 < Ψ.depth; rw [hΨd']; omega)
      have hact1 : (Φ₁.toMLPSpec Real.relu).layerActivation ⟨k, by omega⟩ = Real.relu :=
        (Φ₁.toMLPSpec Real.relu).layerActivation_of_lt _ (by
          change k + 1 < Φ₁.depth; dsimp [NeuralNet.depth]; omega)
      rw [hactΨ, hact1]
      congr 1
      have hmat : Matrix.mulVec (Ψ.weights ⟨k, by omega⟩)
            ((Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu) xΨ ⟨k, by omega⟩) r =
          Matrix.mulVec (Φ₁.weights ⟨k, by omega⟩)
            ((Φ₁.toMLPSpec Real.relu).evalPrefix (Φ₁.toParameters Real.relu) x₁ ⟨k, by omega⟩)
            (r.cast (compWidths_le Φ₁ Φ₂ hk (by omega))) := by
        simp only [Matrix.mulVec, dotProduct]
        have hcompW : ∀ c : Fin (Ψ.widths ⟨k, by omega⟩), Ψ.weights ⟨k, by omega⟩ r c =
            Φ₁.weights ⟨k, by omega⟩ (r.cast (compWidths_le Φ₁ Φ₂ hk (by omega)))
              (c.cast (compWidths_le Φ₁ Φ₂ hk' (by omega))) := fun c ↦
          compWeight_lt Φ₁ Φ₂ ⟨k, by omega⟩ hk (compWidths_le Φ₁ Φ₂ hk' (by omega))
            (compWidths_le Φ₁ Φ₂ hk (by omega)) r c
        simp_rw [hcompW, ih hk']
        exact Fintype.sum_equiv (Fin.castOrderIso (compWidths_le Φ₁ Φ₂ hk' (by omega))).toEquiv
          _ _ fun _ ↦ rfl
      have hbias : Ψ.biases ⟨k, by omega⟩ r =
          Φ₁.biases ⟨k, by omega⟩ (r.cast (compWidths_le Φ₁ Φ₂ hk (by omega))) :=
        compBias_lt Φ₁ Φ₂ ⟨k, by omega⟩ hk (compWidths_le Φ₁ Φ₂ hk (by omega)) r
      rw [hmat, hbias]
  have hhm : compWidths Φ₁ Φ₂ ⟨Φ₁.depthMinusOne + 1, by omega⟩ = d' + d' :=
    compWidths_mid Φ₁ Φ₂ (by omega)
  have hsplice1 : ∀ r : Fin (Ψ.widths ⟨Φ₁.depthMinusOne + 1, by omega⟩),
      (Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu) xΨ
          ⟨Φ₁.depthMinusOne + 1, by omega⟩ r =
        match finSumFinEquiv.symm (r.cast hhm) with
        | Sum.inl j => Real.relu (y j)
        | Sum.inr j => Real.relu (-(y j)) := by
    intro r
    rw [NeuralNet.evalPrefix_succ_at Ψ Real.relu xΨ Φ₁.depthMinusOne (by omega) r,
      (Ψ.toMLPSpec Real.relu).layerActivation_of_lt _ (by
        change Φ₁.depthMinusOne + 1 < Ψ.depth; rw [hΨd']; omega)]
    let iLast : Fin Φ₁.depth := ⟨Φ₁.depthMinusOne, Nat.lt_succ_self _⟩
    have hlast' : Φ₁.widths iLast.succ = d' := Φ₁.hlast
    have hk0_1 : Φ₁.depthMinusOne < Φ₁.depthMinusOne + 2 := Nat.lt_succ_of_lt iLast.isLt
    have hy_def : ∀ j : Fin d', y j = Matrix.mulVec (Φ₁.weights iLast)
          ((Φ₁.toMLPSpec Real.relu).evalPrefix (Φ₁.toParameters Real.relu) x₁ iLast.castSucc)
          (j.cast hlast'.symm) + Φ₁.biases iLast (j.cast hlast'.symm) := fun j ↦ by
      rw [show y j = Φ₁.realize Real.relu x j from rfl,
        NeuralNet.realize_at Φ₁ Real.relu x j (Φ₁.depthMinusOne + 1) h1d (j.cast hlast'.symm) rfl,
        NeuralNet.evalPrefix_succ_at Φ₁ Real.relu (x ∘ Fin.cast Φ₁.h0) Φ₁.depthMinusOne
          iLast.isLt (j.cast hlast'.symm) hk0_1,
        MLPSpec.layerActivation_of_val_add_one_eq _ _ rfl]
      rfl
    have hc0 : compWidths Φ₁ Φ₂ ⟨Φ₁.depthMinusOne, by omega⟩ =
        Φ₁.widths iLast.castSucc := compWidths_le Φ₁ Φ₂ le_rfl (by omega)
    have hc0' : Ψ.widths (⟨Φ₁.depthMinusOne, by omega⟩ : Fin Ψ.depth).castSucc =
        Φ₁.widths iLast.castSucc := hc0
    rcases hs : finSumFinEquiv.symm (r.cast hhm) with j | j
    · have hw : ∀ c : Fin (Ψ.widths (⟨Φ₁.depthMinusOne, by omega⟩ : Fin Ψ.depth).castSucc),
          Ψ.weights ⟨Φ₁.depthMinusOne, by omega⟩ r c =
          Φ₁.weights iLast (j.cast hlast'.symm) (c.cast hc0') := fun c ↦ by
        have hcw := compWeight_mid1 Φ₁ Φ₂ ⟨Φ₁.depthMinusOne, by omega⟩ rfl hc0 hhm hlast' r c
        rwa [hs] at hcw
      have hb : Ψ.biases ⟨Φ₁.depthMinusOne, by omega⟩ r =
          Φ₁.biases iLast (j.cast hlast'.symm) := by
        have hcb := compBias_mid1 Φ₁ Φ₂ ⟨Φ₁.depthMinusOne, by omega⟩ rfl hhm hlast' r
        rwa [hs] at hcb
      have hmul : Matrix.mulVec (Ψ.weights ⟨Φ₁.depthMinusOne, by omega⟩)
            ((Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu) xΨ
              ⟨Φ₁.depthMinusOne, by omega⟩) r =
          Matrix.mulVec (Φ₁.weights iLast)
            ((Φ₁.toMLPSpec Real.relu).evalPrefix (Φ₁.toParameters Real.relu) x₁ iLast.castSucc)
            (j.cast hlast'.symm) := by
        simp only [Matrix.mulVec, dotProduct]
        refine Fintype.sum_equiv (Fin.castOrderIso hc0').toEquiv _ _ fun c ↦ ?_
        rw [hw c, hprefix1 Φ₁.depthMinusOne le_rfl c]; rfl
      rw [hmul, hb, ← hy_def j]
    · have hw : ∀ c : Fin (Ψ.widths (⟨Φ₁.depthMinusOne, by omega⟩ : Fin Ψ.depth).castSucc),
          Ψ.weights ⟨Φ₁.depthMinusOne, by omega⟩ r c =
          -(Φ₁.weights iLast (j.cast hlast'.symm) (c.cast hc0')) := fun c ↦ by
        have hcw := compWeight_mid1 Φ₁ Φ₂ ⟨Φ₁.depthMinusOne, by omega⟩ rfl hc0 hhm hlast' r c
        rwa [hs] at hcw
      have hb : Ψ.biases ⟨Φ₁.depthMinusOne, by omega⟩ r =
          -(Φ₁.biases iLast (j.cast hlast'.symm)) := by
        have hcb := compBias_mid1 Φ₁ Φ₂ ⟨Φ₁.depthMinusOne, by omega⟩ rfl hhm hlast' r
        rwa [hs] at hcb
      have hmul : Matrix.mulVec (Ψ.weights ⟨Φ₁.depthMinusOne, by omega⟩)
            ((Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu) xΨ
              ⟨Φ₁.depthMinusOne, by omega⟩) r =
          -(Matrix.mulVec (Φ₁.weights iLast)
            ((Φ₁.toMLPSpec Real.relu).evalPrefix (Φ₁.toParameters Real.relu) x₁ iLast.castSucc)
            (j.cast hlast'.symm)) := by
        simp only [Matrix.mulVec, dotProduct]
        simp_rw [hw, neg_mul, Finset.sum_neg_distrib]; congr 1
        refine Fintype.sum_equiv (Fin.castOrderIso hc0').toEquiv _ _ fun c ↦ ?_
        rw [hprefix1 Φ₁.depthMinusOne le_rfl c]; rfl
      rw [hmul, hb, ← neg_add, ← hy_def j]
  have hhr1 : compWidths Φ₁ Φ₂ ⟨Φ₁.depthMinusOne + 2, by omega⟩ = Φ₂.widths ⟨1, by omega⟩ :=
    compWidths_add Φ₁ Φ₂ le_rfl (Nat.succ_pos _) (by omega)
  have hsplice2 : ∀ r : Fin (Ψ.widths ⟨Φ₁.depthMinusOne + 2, by omega⟩),
      (Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu) xΨ
          ⟨Φ₁.depthMinusOne + 2, by omega⟩ r =
        (Φ₂.toMLPSpec Real.relu).evalPrefix (Φ₂.toParameters Real.relu) y₂ ⟨1, by omega⟩
          (r.cast hhr1) := by
    intro r
    rw [NeuralNet.evalPrefix_succ_at Ψ Real.relu xΨ (Φ₁.depthMinusOne + 1) (by omega) r,
      NeuralNet.evalPrefix_succ_at Φ₂ Real.relu y₂ 0 (Nat.succ_pos _) (r.cast hhr1)]
    have hact_eq : (Ψ.toMLPSpec Real.relu).layerActivation ⟨Φ₁.depthMinusOne + 1, by omega⟩ =
        (Φ₂.toMLPSpec Real.relu).layerActivation ⟨0, Nat.succ_pos _⟩ := by
      by_cases h0 : (1 : ℕ) < Φ₂.depth
      · rw [(Ψ.toMLPSpec Real.relu).layerActivation_of_lt _ (by
            change Φ₁.depthMinusOne + 1 + 1 < Ψ.depth; rw [hΨd']; omega),
          (Φ₂.toMLPSpec Real.relu).layerActivation_of_lt _ (by change 0 + 1 < Φ₂.depth; exact h0)]
      · rw [(Ψ.toMLPSpec Real.relu).layerActivation_of_val_add_one_eq _ (by
            change Φ₁.depthMinusOne + 1 + 1 = Ψ.depth; rw [hΨd']; dsimp [NeuralNet.depth] at h0
            omega),
          (Φ₂.toMLPSpec Real.relu).layerActivation_of_val_add_one_eq _ (by
            change 0 + 1 = Φ₂.depth; dsimp [NeuralNet.depth] at h0; omega)]
    rw [hact_eq]; congr 1
    have hhb : Ψ.biases ⟨Φ₁.depthMinusOne + 1, by omega⟩ r =
        Φ₂.biases ⟨0, Nat.succ_pos _⟩ (r.cast hhr1) :=
      compBias_mid2 Φ₁ Φ₂ ⟨Φ₁.depthMinusOne + 1, by omega⟩ rfl hhr1 r
    rw [hhb]; congr 1
    simp only [Matrix.mulVec, dotProduct]
    have hhm' : Ψ.widths (⟨Φ₁.depthMinusOne + 1, by omega⟩ : Fin Ψ.depth).castSucc = d' + d' := hhm
    rw [← Equiv.sum_comp (Fin.castOrderIso hhm').toEquiv.symm, ← Equiv.sum_comp finSumFinEquiv,
      Fintype.sum_sum_type]
    have hcast_eq : ∀ z : Fin (d' + d'),
        (Fin.castOrderIso hhm').toEquiv.symm z = z.cast hhm'.symm := fun _ ↦ rfl
    simp_rw [hcast_eq]
    have hL : ∀ k : Fin d',
        Ψ.weights ⟨Φ₁.depthMinusOne + 1, by omega⟩ r
            ((finSumFinEquiv (Sum.inl k)).cast hhm'.symm) *
          (Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu) xΨ
            ⟨Φ₁.depthMinusOne + 1, by omega⟩ ((finSumFinEquiv (Sum.inl k)).cast hhm'.symm) =
        Φ₂.weights ⟨0, Nat.succ_pos _⟩ (r.cast hhr1) (k.cast Φ₂.h0.symm) * Real.relu (y k) :=
      fun k ↦ by
        let cL : Fin (compWidths Φ₁ Φ₂ ⟨Φ₁.depthMinusOne + 1, by omega⟩) :=
          (finSumFinEquiv (Sum.inl k)).cast hhm.symm
        have hsym : finSumFinEquiv.symm (cL.cast hhm) = Sum.inl k := by
          rw [show cL.cast hhm = finSumFinEquiv (Sum.inl k) from Fin.ext rfl,
            Equiv.symm_apply_apply]
        have hw : Ψ.weights ⟨Φ₁.depthMinusOne + 1, by omega⟩ r
              ((finSumFinEquiv (Sum.inl k)).cast hhm'.symm) =
            Φ₂.weights ⟨0, Nat.succ_pos _⟩ (r.cast hhr1) (k.cast Φ₂.h0.symm) := by
          have hcw := compWeight_mid2 Φ₁ Φ₂ ⟨Φ₁.depthMinusOne + 1, by omega⟩ rfl hhm hhr1 r cL
          rwa [hsym] at hcw
        have hp : (Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu) xΨ
              ⟨Φ₁.depthMinusOne + 1, by omega⟩ ((finSumFinEquiv (Sum.inl k)).cast hhm'.symm) =
            Real.relu (y k) := by
          have hp0 := hsplice1 cL; rwa [hsym] at hp0
        rw [hw, hp]
    have hR : ∀ k : Fin d',
        Ψ.weights ⟨Φ₁.depthMinusOne + 1, by omega⟩ r
            ((finSumFinEquiv (Sum.inr k)).cast hhm'.symm) *
          (Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu) xΨ
            ⟨Φ₁.depthMinusOne + 1, by omega⟩ ((finSumFinEquiv (Sum.inr k)).cast hhm'.symm) =
        -(Φ₂.weights ⟨0, Nat.succ_pos _⟩ (r.cast hhr1) (k.cast Φ₂.h0.symm) *
          Real.relu (-(y k))) := fun k ↦ by
      let cR : Fin (compWidths Φ₁ Φ₂ ⟨Φ₁.depthMinusOne + 1, by omega⟩) :=
        (finSumFinEquiv (Sum.inr k)).cast hhm.symm
      have hsym : finSumFinEquiv.symm (cR.cast hhm) = Sum.inr k := by
        rw [show cR.cast hhm = finSumFinEquiv (Sum.inr k) from Fin.ext rfl, Equiv.symm_apply_apply]
      have hw : Ψ.weights ⟨Φ₁.depthMinusOne + 1, by omega⟩ r
            ((finSumFinEquiv (Sum.inr k)).cast hhm'.symm) =
          -(Φ₂.weights ⟨0, Nat.succ_pos _⟩ (r.cast hhr1) (k.cast Φ₂.h0.symm)) := by
        have hcw := compWeight_mid2 Φ₁ Φ₂ ⟨Φ₁.depthMinusOne + 1, by omega⟩ rfl hhm hhr1 r cR
        rwa [hsym] at hcw
      have hp : (Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu) xΨ
            ⟨Φ₁.depthMinusOne + 1, by omega⟩ ((finSumFinEquiv (Sum.inr k)).cast hhm'.symm) =
          Real.relu (-(y k)) := by
        have hp0 := hsplice1 cR; rwa [hsym] at hp0
      rw [hw, hp, neg_mul]
    simp_rw [hL, hR, Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    have hdiff : ∀ k : Fin d',
        Φ₂.weights ⟨0, Nat.succ_pos _⟩ (r.cast hhr1) (k.cast Φ₂.h0.symm) * Real.relu (y k) -
          Φ₂.weights ⟨0, Nat.succ_pos _⟩ (r.cast hhr1) (k.cast Φ₂.h0.symm) *
            Real.relu (-(y k)) =
        Φ₂.weights ⟨0, Nat.succ_pos _⟩ (r.cast hhr1) (k.cast Φ₂.h0.symm) * y k := fun k ↦ by
      rw [← mul_sub, Real.relu_sub_relu_neg]
    simp_rw [hdiff]
    exact Fintype.sum_equiv (Fin.castOrderIso Φ₂.h0.symm).toEquiv _ _ fun k ↦ by simp [y₂]
  have hprefix2 : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ Φ₂.depthMinusOne + 1)
      (r : Fin (Ψ.widths ⟨Φ₁.depthMinusOne + 1 + j, by omega⟩)),
      (Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu) xΨ
          ⟨Φ₁.depthMinusOne + 1 + j, by omega⟩ r =
        (Φ₂.toMLPSpec Real.relu).evalPrefix (Φ₂.toParameters Real.relu) y₂ ⟨j, by omega⟩
          (r.cast (compWidths_add Φ₁ Φ₂ hj1 hj2 (by omega))) := by
    intro j
    induction j with
    | zero => intro hj1; exact absurd hj1 (by decide)
    | succ j ih =>
      intro hj1 hj2 r
      cases j with
      | zero => exact hsplice2 r
      | succ j =>
        have hj_ge1 : 1 ≤ j + 1 := Nat.succ_pos _
        have hj_le : j + 1 ≤ Φ₂.depthMinusOne + 1 := Nat.le_of_succ_le hj2
        change (Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu) xΨ
            ⟨(Φ₁.depthMinusOne + 1 + (j + 1)) + 1, by omega⟩ r =
          (Φ₂.toMLPSpec Real.relu).evalPrefix (Φ₂.toParameters Real.relu) y₂
            ⟨(j + 1) + 1, by omega⟩ (r.cast (compWidths_add Φ₁ Φ₂ hj1 hj2 (by omega)))
        rw [NeuralNet.evalPrefix_succ_at Ψ Real.relu xΨ (Φ₁.depthMinusOne + 1 + (j + 1))
            (by omega) r,
          NeuralNet.evalPrefix_succ_at Φ₂ Real.relu y₂ (j + 1) (by omega)
            (r.cast (compWidths_add Φ₁ Φ₂ hj1 hj2 (by omega)))]
        have hact_eq : (Ψ.toMLPSpec Real.relu).layerActivation
              ⟨Φ₁.depthMinusOne + 1 + (j + 1), by omega⟩ =
            (Φ₂.toMLPSpec Real.relu).layerActivation ⟨j + 1, by omega⟩ := by
          by_cases hlt : j + 2 < Φ₂.depth
          · rw [(Ψ.toMLPSpec Real.relu).layerActivation_of_lt _ (by
                change Φ₁.depthMinusOne + 1 + (j + 1) + 1 < Ψ.depth; rw [hΨd']; omega),
              (Φ₂.toMLPSpec Real.relu).layerActivation_of_lt _ (by
                change j + 1 + 1 < Φ₂.depth; exact hlt)]
          · rw [(Ψ.toMLPSpec Real.relu).layerActivation_of_val_add_one_eq _ (by
                change Φ₁.depthMinusOne + 1 + (j + 1) + 1 = Ψ.depth; rw [hΨd']
                dsimp [NeuralNet.depth] at hlt; omega),
              (Φ₂.toMLPSpec Real.relu).layerActivation_of_val_add_one_eq _ (by
                change j + 1 + 1 = Φ₂.depth; dsimp [NeuralNet.depth] at hlt; omega)]
        rw [hact_eq]; congr 1
        let idx : Fin (Φ₁.depthMinusOne + Φ₂.depthMinusOne + 2) :=
          ⟨Φ₁.depthMinusOne + 1 + (j + 1), by omega⟩
        have hidx_j : (⟨idx.1 - (Φ₁.depthMinusOne + 1), by omega⟩ :
            Fin (Φ₂.depthMinusOne + 1)) = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
        have hhc := compWidths_add Φ₁ Φ₂ hj_ge1 hj_le (by omega)
        have hhr := compWidths_add Φ₁ Φ₂ hj1 hj2 (by omega)
        have hbias : Ψ.biases ⟨Φ₁.depthMinusOne + 1 + (j + 1), by omega⟩ r =
            Φ₂.biases ⟨j + 1, by omega⟩ (r.cast hhr) := by
          refine (compBias_gt Φ₁ Φ₂ idx (by dsimp [idx]; omega)
            (hhr.trans (congrArg Φ₂.widths (congrArg Fin.succ hidx_j.symm))) r).trans ?_
          have hc : ∀ (a : Fin (Φ₂.depthMinusOne + 1)) (ha : a = ⟨j + 1, by omega⟩)
              (hr1 : compWidths Φ₁ Φ₂ idx.succ = Φ₂.widths a.succ),
              Φ₂.biases a (r.cast hr1) = Φ₂.biases ⟨j + 1, by omega⟩ (r.cast hhr) := by
            rintro a rfl _; rfl
          exact hc _ hidx_j _
        rw [hbias]; congr 1; simp only [Matrix.mulVec, dotProduct]
        have hmat : ∀ c : Fin (Ψ.widths ⟨Φ₁.depthMinusOne + 1 + (j + 1), by omega⟩),
            Ψ.weights ⟨Φ₁.depthMinusOne + 1 + (j + 1), by omega⟩ r c =
            Φ₂.weights ⟨j + 1, by omega⟩ (r.cast hhr) (c.cast hhc) := fun c ↦ by
          refine (compWeight_gt Φ₁ Φ₂ idx (by dsimp [idx]; omega)
            (hhc.trans (congrArg Φ₂.widths (congrArg Fin.castSucc hidx_j.symm)))
            (hhr.trans (congrArg Φ₂.widths (congrArg Fin.succ hidx_j.symm))) r c).trans ?_
          have hc : ∀ (a : Fin (Φ₂.depthMinusOne + 1)) (ha : a = ⟨j + 1, by omega⟩)
              (hr1 : compWidths Φ₁ Φ₂ idx.succ = Φ₂.widths a.succ)
              (hc1 : compWidths Φ₁ Φ₂ idx.castSucc = Φ₂.widths a.castSucc),
              Φ₂.weights a (r.cast hr1) (c.cast hc1) =
                Φ₂.weights ⟨j + 1, by omega⟩ (r.cast hhr) (c.cast hhc) := by
            rintro a rfl _ _; rfl
          exact hc _ hidx_j _ _
        have ih' : ∀ c : Fin (Ψ.widths ⟨Φ₁.depthMinusOne + 1 + (j + 1), by omega⟩),
            (Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu) xΨ
                ⟨Φ₁.depthMinusOne + 1 + (j + 1), by omega⟩ c =
              (Φ₂.toMLPSpec Real.relu).evalPrefix (Φ₂.toParameters Real.relu) y₂
                ⟨j + 1, by omega⟩ (c.cast hhc) := fun c ↦ ih hj_ge1 hj_le c
        simp_rw [hmat, ih']
        exact Fintype.sum_equiv (Fin.castOrderIso hhc).toEquiv _ _ fun _ ↦ rfl
  ext j
  let rΨ : Fin (Ψ.widths ⟨Φ₁.depthMinusOne + 1 + (Φ₂.depthMinusOne + 1), by omega⟩) :=
    (j.cast Ψ.hlast.symm).cast (congrArg Ψ.widths
      (Fin.ext (by dsimp [Fin.last, Ψ, reluComp, NeuralNet.depth]; omega)))
  rw [NeuralNet.realize_at Ψ Real.relu x j (Φ₁.depthMinusOne + 1 + (Φ₂.depthMinusOne + 1))
      (by dsimp [NeuralNet.depth, Ψ, reluComp]; omega) rΨ rfl,
    NeuralNet.realize_at Φ₂ Real.relu y j (Φ₂.depthMinusOne + 1) rfl
      (rΨ.cast (compWidths_add Φ₁ Φ₂ (Nat.succ_pos _) le_rfl (by omega))) rfl]
  exact hprefix2 (Φ₂.depthMinusOne + 1) (Nat.succ_pos _) le_rfl rΨ

end ReLUComp

end Papers.arxiv_2606_08727
