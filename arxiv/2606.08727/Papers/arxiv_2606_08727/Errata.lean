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

public import Papers.arxiv_2606_08727.NeuralNets

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancies for Lemma B.2 (`arXiv:2606.08727`)

Counterexamples documenting statement discrepancies in the ReLU linear-combination lemma
(Lemma B.2, Appendix B of `arxiv_version.tex`), which states that for networks
`Φ₁, …, Φₙ` of depth at most `L` and coefficients `a₁, …, aₙ ∈ ℝ`, a depth-`L` network `Ψ`
realizing `∑ i, a_i • R_ρ(Φ_i)` satisfies `M(Ψ) ≤ 2 * ∑ i, (M(Φ_i) + L(Φ_i))` and
`B(Ψ) ≤ max_i (|a_i| * max {1, B(Φ_i)})`.

## Main declarations

- `Papers.arxiv_2606_08727.realize_const_of_exists_zero_layer`: any network with an all-zero
  layer realizes a constant function.
- `Papers.arxiv_2606_08727.nn_lincomb_connectivity_counterexample`: for `n = 1`, `d = d' = 1`,
  `L = 10`, `a = 1`, `Φ = idNet 1`, every depth-`10` network realizing `id` has `M(Ψ) ≥ 10 > 4`.
- `Papers.arxiv_2606_08727.nn_lincomb_weightBound_depthOne_counterexample`: for `n = 2`,
  `d = d' = 1`, `L = 1`, `a₁ = a₂ = 1`, `Φ₁ = Φ₂ = idNet 1`, any depth-`1` network realizing
  `x ↦ 2 * x` has `B(Ψ) ≥ 2 > 1`.
- `Papers.arxiv_2606_08727.sharpReLUNet`: depth-`2` scalar ReLU network realizing
  `x ↦ 10 * Real.relu (10 * x - 10)` with `connectivity = 3` and `weightBound = 10`.
- `Papers.arxiv_2606_08727.nn_lincomb_joint_counterexample`: for `n = 1`, `L = Φ.depth = 2`,
  `Φ = sharpReLUNet`, and `a = 1 / 10`, the bounds `M(Ψ) ≤ 10` and `B(Ψ) ≤ 1` cannot both hold.

## Source correspondence

- `arxiv_version.tex`, Lemma B.2 (Appendix B):
  `nn_lincomb_connectivity_counterexample`, `nn_lincomb_weightBound_depthOne_counterexample`,
  `nn_lincomb_joint_counterexample`.
-/

@[expose] public section

noncomputable section

open TauCeti.Neuromanifold
open scoped Finset

namespace Papers.arxiv_2606_08727

/-! ### 1. Constant Realizations from Zero Layers and Depth-Padding Connectivity -/

/-- If a neural network has a layer whose weight matrix and bias vector have zero nonzero entries,
then its realization is constant across all inputs for any activation function. -/
theorem realize_const_of_exists_zero_layer {d d' : ℕ} (Ψ : NeuralNet d d') (ρ : ℝ → ℝ)
    (hzero : ∃ i : Fin Ψ.depth,
      NeuralNet.nonZeroMatrixCount (Ψ.weights i) + NeuralNet.nonZeroVecCount (Ψ.biases i) = 0)
    (x y : Fin d → ℝ) :
    Ψ.realize ρ x = Ψ.realize ρ y := by
  obtain ⟨i, hi⟩ := hzero
  have hm : NeuralNet.nonZeroMatrixCount (Ψ.weights i) = 0 := by omega
  have hb : NeuralNet.nonZeroVecCount (Ψ.biases i) = 0 := by omega
  change (Finset.univ.filter fun p : Fin (Ψ.widths i.succ) × Fin (Ψ.widths i.castSucc) ↦
    Ψ.weights i p.1 p.2 ≠ 0).card = 0 at hm
  change (Finset.univ.filter fun r : Fin (Ψ.widths i.succ) ↦ Ψ.biases i r ≠ 0).card = 0 at hb
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm hb
  have hw : Ψ.weights i = 0 :=
    Matrix.ext fun r c ↦ not_not.mp (hm (Finset.mem_univ (r, c)))
  have hbv : Ψ.biases i = 0 :=
    funext fun r ↦ not_not.mp (hb (Finset.mem_univ r))
  have heval : ∀ z : Fin d → ℝ,
      (Ψ.toMLPSpec ρ).evalPrefix (Ψ.toParameters ρ) (z ∘ Fin.cast Ψ.h0) i.succ =
        fun _ ↦ (Ψ.toMLPSpec ρ).layerActivation i 0 := fun z ↦ by
    rw [MLPSpec.evalPrefix_succ]
    ext r
    change (Ψ.toMLPSpec ρ).layerActivation i
        (Matrix.mulVec (Ψ.weights i) _ r + Ψ.biases i r) =
      (Ψ.toMLPSpec ρ).layerActivation i 0
    rw [hw, hbv, Matrix.zero_mulVec, Pi.zero_apply, add_zero]
  have hsucc :
      (Ψ.toMLPSpec ρ).evalPrefix (Ψ.toParameters ρ) (x ∘ Fin.cast Ψ.h0) i.succ =
        (Ψ.toMLPSpec ρ).evalPrefix (Ψ.toParameters ρ) (y ∘ Fin.cast Ψ.h0) i.succ :=
    (heval x).trans (heval y).symm
  have hlast := MLPSpec.evalPrefix_congr_of_le (Ψ.toMLPSpec ρ) hsucc
    (fun _ _ ↦ rfl) (Fin.le_last i.succ)
  rw [NeuralNet.realize_def, NeuralNet.realize_def]
  ext j
  dsimp only
  rw [MLPSpec.realize_def, MLPSpec.realize_def, hlast]

/-- Counterexample showing that the connectivity bound `M(Ψ) ≤ 2 * (M(Φ) + L(Φ))` cannot hold
uniformly when padding a shallow network (`Φ = idNet 1`, depth `1`) to larger depth `L = 10`. -/
theorem nn_lincomb_connectivity_counterexample :
    ¬ ∃ Ψ : NeuralNet 1 1,
      Ψ.depth = 10 ∧
      Ψ.connectivity ≤ 2 * ((idNet 1).connectivity + (idNet 1).depth) ∧
      Ψ.realize Real.relu = (idNet 1).realize Real.relu := by
  rintro ⟨Ψ, hdepth, hconn, hreal⟩
  rw [idNet_connectivity, idNet_depth] at hconn
  have hpos : ∀ i : Fin Ψ.depth,
      1 ≤ NeuralNet.nonZeroMatrixCount (Ψ.weights i) +
        NeuralNet.nonZeroVecCount (Ψ.biases i) := by
    intro i
    by_contra hlt
    have hzero :
        NeuralNet.nonZeroMatrixCount (Ψ.weights i) +
          NeuralNet.nonZeroVecCount (Ψ.biases i) = 0 := by omega
    have hconst := realize_const_of_exists_zero_layer Ψ Real.relu ⟨i, hzero⟩
      (fun _ ↦ 0) (fun _ ↦ 1)
    rw [hreal, idNet_realize, idNet_realize] at hconst
    have h01 : (0 : ℝ) = 1 := congrFun hconst 0
    norm_num at h01
  have hle : Ψ.depth ≤ Ψ.connectivity := by
    rw [NeuralNet.connectivity_def]
    calc
      Ψ.depth = ∑ _i : Fin Ψ.depth, 1 := by simp
      _ ≤ ∑ i : Fin Ψ.depth,
          (NeuralNet.nonZeroMatrixCount (Ψ.weights i) +
            NeuralNet.nonZeroVecCount (Ψ.biases i)) := Finset.sum_le_sum fun i _ ↦ hpos i
  omega

/-! ### 2. Depth-`1` Weight Magnitude Counterexample -/

/-- Any depth-`1` scalar network `Ψ : NeuralNet 1 1` realizes an affine function `x ↦ w * x + b`
with slope bounded in magnitude by `Ψ.weightBound`. -/
private lemma exists_linear_eq_of_depth_one (Ψ : NeuralNet 1 1) (hdepth : Ψ.depth = 1)
    (ρ : ℝ → ℝ) :
    ∃ w b : ℝ, |w| ≤ Ψ.weightBound ∧ ∀ x : ℝ, Ψ.realizeScalar ρ x = w * x + b := by
  have hdmo : Ψ.depthMinusOne = 0 := by rw [NeuralNet.depth_def] at hdepth; omega
  have hk0 : (0 : ℕ) < Ψ.depthMinusOne + 1 := by omega
  have hk1 : (1 : ℕ) < Ψ.depthMinusOne + 2 := by omega
  have hk0_2 : (0 : ℕ) < Ψ.depthMinusOne + 2 := by omega
  let i0 : Fin Ψ.depth := ⟨0, hk0⟩
  have hlast_idx : (⟨1, hk1⟩ : Fin (Ψ.depthMinusOne + 2)) = Fin.last (Ψ.depthMinusOne + 1) :=
    Fin.ext (by simp [Fin.last, hdmo])
  let r0 : Fin (Ψ.widths ⟨1, hk1⟩) :=
    ⟨0, by rw [hlast_idx, Ψ.hlast]; exact Nat.one_pos⟩
  have hzero_idx : i0.castSucc = 0 := Fin.ext rfl
  let c0 : Fin (Ψ.widths i0.castSucc) :=
    ⟨0, by rw [hzero_idx, Ψ.h0]; exact Nat.one_pos⟩
  refine ⟨Ψ.weights i0 r0 c0, Ψ.biases i0 r0, Ψ.abs_weight_le_weightBound i0 r0 c0, fun x ↦ ?_⟩
  rw [NeuralNet.realizeScalar_def,
    NeuralNet.realize_at Ψ ρ (fun _ ↦ x) 0 1 hdepth.symm r0 rfl,
    NeuralNet.evalPrefix_succ_at Ψ ρ ((fun _ ↦ x) ∘ Fin.cast Ψ.h0) 0 hk0 r0 hk0_2,
    MLPSpec.layerActivation_of_val_add_one_eq _ _ (by dsimp; exact hdepth.symm)]
  dsimp only [id_eq]
  have hev0 :
      (Ψ.toMLPSpec ρ).evalPrefix (Ψ.toParameters ρ) ((fun _ ↦ x) ∘ Fin.cast Ψ.h0) ⟨0, hk0_2⟩ =
        (fun _ ↦ x) ∘ Fin.cast Ψ.h0 :=
    MLPSpec.evalPrefix_zero _ _ _
  rw [hev0]
  simp only [Matrix.mulVec, dotProduct]
  have hsum :
      (∑ c : Fin (Ψ.widths i0.castSucc), Ψ.weights i0 r0 c * x) = Ψ.weights i0 r0 c0 * x := by
    refine Fintype.sum_eq_single c0 fun c hc ↦ absurd (Fin.ext ?_) hc
    have hwc : Ψ.widths i0.castSucc = 1 := by rw [hzero_idx, Ψ.h0]
    have hc_lt := c.isLt
    omega
  change (∑ c : Fin (Ψ.widths i0.castSucc), Ψ.weights i0 r0 c * x) + Ψ.biases i0 r0 =
    Ψ.weights i0 r0 c0 * x + Ψ.biases i0 r0
  rw [hsum]

/-- Counterexample showing that at depth `1` with `n = 2` summands (`a₁ = a₂ = 1`,
`Φ₁ = Φ₂ = idNet 1`), the weight magnitude of any realizing depth-`1` network must be at least
`2`, exceeding `max_{i} (|a_i| * max {1, B(Φ_i)}) = 1`. -/
theorem nn_lincomb_weightBound_depthOne_counterexample :
    ¬ ∃ Ψ : NeuralNet 1 1,
      Ψ.depth = 1 ∧
      Ψ.weightBound ≤ 1 ∧
      ∀ x : Fin 1 → ℝ,
        Ψ.realize Real.relu x = (idNet 1).realize Real.relu x + (idNet 1).realize Real.relu x := by
  rintro ⟨Ψ, hdepth, hbound, hreal⟩
  obtain ⟨w, b, hw, hform⟩ := exists_linear_eq_of_depth_one Ψ hdepth Real.relu
  have h0 : Ψ.realizeScalar Real.relu 0 = 0 := by
    rw [NeuralNet.realizeScalar_def, hreal (fun _ ↦ 0), idNet_realize]; simp
  have h1 : Ψ.realizeScalar Real.relu 1 = 2 := by
    rw [NeuralNet.realizeScalar_def, hreal (fun _ ↦ 1), idNet_realize]; norm_num
  rw [hform 0] at h0
  rw [hform 1] at h1
  have hw2 : w = 2 := by linarith
  rw [hw2] at hw
  norm_num at hw
  linarith

/-! ### 3. Joint Connectivity and Weight-Bound Counterexample at Depth `2` -/

/-- A depth-`2` scalar ReLU network of hidden width `1` realizing
`x ↦ 10 * Real.relu (10 * x - 10)`, with connectivity `3` and weight bound `10`. -/
def sharpReLUNet : NeuralNet 1 1 where
  depthMinusOne := 1
  widths := fun _ ↦ 1
  h0 := rfl
  hlast := rfl
  weights _ := Matrix.of fun _ _ ↦ (10 : ℝ)
  biases i := if i.1 = 0 then fun _ ↦ (-10 : ℝ) else fun _ ↦ (0 : ℝ)

/-- The depth of `sharpReLUNet` is `2`. -/
@[simp] theorem sharpReLUNet_depth : sharpReLUNet.depth = 2 := rfl

/-- The connectivity of `sharpReLUNet` is `3`. -/
theorem sharpReLUNet_connectivity : sharpReLUNet.connectivity = 3 := by
  rw [NeuralNet.connectivity_def]
  change (∑ i : Fin 2, (NeuralNet.nonZeroMatrixCount (sharpReLUNet.weights i) +
    NeuralNet.nonZeroVecCount (sharpReLUNet.biases i))) = 3
  rw [Fin.sum_univ_two]
  have hw : ∀ i : Fin 2, NeuralNet.nonZeroMatrixCount (sharpReLUNet.weights i) = 1 := fun i ↦ by
    change (Finset.univ.filter fun _p : Fin 1 × Fin 1 ↦ (10 : ℝ) ≠ 0).card = 1
    simp
  have hb0 : NeuralNet.nonZeroVecCount (sharpReLUNet.biases (0 : Fin 2)) = 1 := by
    change (Finset.univ.filter fun _j : Fin 1 ↦ (-10 : ℝ) ≠ 0).card = 1
    simp
  have hb1 : NeuralNet.nonZeroVecCount (sharpReLUNet.biases (1 : Fin 2)) = 0 := by
    change (Finset.univ.filter fun _j : Fin 1 ↦ (0 : ℝ) ≠ 0).card = 0
    simp
  rw [hw 0, hw 1, hb0, hb1]

/-- The weight bound of `sharpReLUNet` is `10`. -/
theorem sharpReLUNet_weightBound : sharpReLUNet.weightBound = 10 := by
  have hle : sharpReLUNet.weightBound ≤ 10 := by
    refine (sharpReLUNet.weightBound_le_iff (by norm_num)).mpr ⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩
    · change |(10 : ℝ)| ≤ 10
      norm_num
    · dsimp [sharpReLUNet]
      split_ifs <;> norm_num
  have hge : 10 ≤ sharpReLUNet.weightBound := by
    have h0 := sharpReLUNet.abs_weight_le_weightBound
      (⟨0, by decide⟩ : Fin sharpReLUNet.depth) ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩
    change |(10 : ℝ)| ≤ sharpReLUNet.weightBound at h0
    norm_num at h0
    exact h0
  exact le_antisymm hle hge

/-- Scalar realization formula for `sharpReLUNet` with ReLU activation. -/
theorem sharpReLUNet_realizeScalar (x : ℝ) :
    sharpReLUNet.realizeScalar Real.relu x = 10 * Real.relu (10 * x - 10) := by
  rw [NeuralNet.realizeScalar_def]
  let x0 : Fin ((sharpReLUNet.toMLPSpec Real.relu).width 0) → ℝ :=
    (fun _ ↦ x) ∘ Fin.cast sharpReLUNet.h0
  let r2 : Fin (sharpReLUNet.widths ⟨2, by decide⟩) := ⟨0, Nat.one_pos⟩
  let r1 : Fin (sharpReLUNet.widths ⟨1, by decide⟩) := ⟨0, Nat.one_pos⟩
  rw [NeuralNet.realize_at sharpReLUNet Real.relu (fun _ ↦ x) 0 2 rfl r2 rfl,
    NeuralNet.evalPrefix_succ_at sharpReLUNet Real.relu x0 1 (by decide) r2,
    MLPSpec.layerActivation_of_val_add_one_eq _ _ rfl]
  dsimp only [id_eq]
  have h1 :
      (sharpReLUNet.toMLPSpec Real.relu).evalPrefix (sharpReLUNet.toParameters Real.relu)
          x0 ⟨1, by decide⟩ r1 =
        Real.relu (10 * x - 10) := by
    rw [NeuralNet.evalPrefix_succ_at sharpReLUNet Real.relu x0 0 (by decide) r1,
      MLPSpec.layerActivation_of_lt _ _ (by decide)]
    have hev0 :
        (sharpReLUNet.toMLPSpec Real.relu).evalPrefix (sharpReLUNet.toParameters Real.relu)
            x0 ⟨0, by decide⟩ = x0 :=
      MLPSpec.evalPrefix_zero _ _ x0
    rw [hev0]
    simp only [Matrix.mulVec, dotProduct]
    change Real.relu ((∑ _c : Fin 1, (10 : ℝ) * x) + (-10 : ℝ)) = Real.relu (10 * x - 10)
    rw [Fin.sum_univ_one]
    ring_nf
  simp only [Matrix.mulVec, dotProduct]
  change (∑ _j : Fin 1, (10 : ℝ) * ((sharpReLUNet.toMLPSpec Real.relu).evalPrefix
      (sharpReLUNet.toParameters Real.relu) x0 ⟨1, by decide⟩ r1)) + (0 : ℝ) =
    10 * Real.relu (10 * x - 10)
  rw [Fin.sum_univ_one, h1, add_zero]

/-- ReLU is `1`-Lipschitz on `ℝ`. -/
private lemma abs_relu_sub_relu_le (u v : ℝ) : |Real.relu u - Real.relu v| ≤ |u - v| := by
  rw [Real.relu_def, Real.relu_def, abs_sub_le_iff]
  rcases max_cases (0 : ℝ) u with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
    rcases max_cases (0 : ℝ) v with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ <;>
    rw [hu1, hv1] <;>
    constructor <;>
    linarith [le_abs_self (u - v), neg_le_abs (u - v), abs_nonneg (u - v)]

/-- Lipschitz bound for any depth-`2` scalar ReLU network `Ψ : NeuralNet 1 1` in terms of
`Ψ.connectivity` and `Ψ.weightBound`. -/
private lemma depth_two_realizeScalar_lipschitz (Ψ : NeuralNet 1 1) (hdepth : Ψ.depth = 2)
    (x y : ℝ) :
    |Ψ.realizeScalar Real.relu x - Ψ.realizeScalar Real.relu y| ≤
      ((Ψ.connectivity / 2 : ℕ) : ℝ) * Ψ.weightBound ^ 2 * |x - y| := by
  have hdmo : Ψ.depthMinusOne = 1 := by rw [NeuralNet.depth_def] at hdepth; omega
  have hk0 : (0 : ℕ) < Ψ.depthMinusOne + 1 := by omega
  have hk1 : (1 : ℕ) < Ψ.depthMinusOne + 1 := by omega
  have hk0_2 : (0 : ℕ) < Ψ.depthMinusOne + 2 := by omega
  have hk1_2 : (1 : ℕ) < Ψ.depthMinusOne + 2 := by omega
  have hk2_2 : (2 : ℕ) < Ψ.depthMinusOne + 2 := by omega
  let i0 : Fin Ψ.depth := ⟨0, hk0⟩
  let i1 : Fin Ψ.depth := ⟨1, hk1⟩
  have hlast_idx : (⟨2, hk2_2⟩ : Fin (Ψ.depthMinusOne + 2)) = Fin.last (Ψ.depthMinusOne + 1) :=
    Fin.ext (by simp [Fin.last, hdmo])
  let r0 : Fin (Ψ.widths ⟨2, hk2_2⟩) := ⟨0, by rw [hlast_idx, Ψ.hlast]; exact Nat.one_pos⟩
  have hzero_idx : i0.castSucc = 0 := Fin.ext rfl
  let c0 : Fin (Ψ.widths i0.castSucc) := ⟨0, by rw [hzero_idx, Ψ.h0]; exact Nat.one_pos⟩
  let w : ℕ := Ψ.widths ⟨1, hk1_2⟩
  have heval : ∀ t : ℝ,
      Ψ.realizeScalar Real.relu t =
        (∑ j : Fin w,
          Ψ.weights i1 r0 j * Real.relu (Ψ.weights i0 j c0 * t + Ψ.biases i0 j)) +
          Ψ.biases i1 r0 := fun t ↦ by
    rw [NeuralNet.realizeScalar_def,
      NeuralNet.realize_at Ψ Real.relu (fun _ ↦ t) 0 2 hdepth.symm r0 rfl,
      NeuralNet.evalPrefix_succ_at Ψ Real.relu ((fun _ ↦ t) ∘ Fin.cast Ψ.h0) 1 hk1 r0 hk1_2,
      MLPSpec.layerActivation_of_val_add_one_eq _ _ (by dsimp; exact hdepth.symm)]
    dsimp only [id_eq]
    have hhid : ∀ j : Fin w,
        (Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu)
            ((fun _ ↦ t) ∘ Fin.cast Ψ.h0) ⟨1, hk1_2⟩ j =
          Real.relu (Ψ.weights i0 j c0 * t + Ψ.biases i0 j) := fun j ↦ by
      rw [NeuralNet.evalPrefix_succ_at Ψ Real.relu ((fun _ ↦ t) ∘ Fin.cast Ψ.h0) 0 hk0 j hk0_2,
        MLPSpec.layerActivation_of_lt _ _ (by dsimp; rw [hdepth]; decide)]
      have hev0 :
          (Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu)
              ((fun _ ↦ t) ∘ Fin.cast Ψ.h0) ⟨0, hk0_2⟩ =
            (fun _ ↦ t) ∘ Fin.cast Ψ.h0 :=
        MLPSpec.evalPrefix_zero _ _ _
      rw [hev0]
      simp only [Matrix.mulVec, dotProduct]
      have hsum0 :
          (∑ c : Fin (Ψ.widths i0.castSucc), Ψ.weights i0 j c * t) = Ψ.weights i0 j c0 * t := by
        refine Fintype.sum_eq_single c0 fun c hc ↦ absurd (Fin.ext ?_) hc
        have hwc : Ψ.widths i0.castSucc = 1 := by rw [hzero_idx, Ψ.h0]
        have hc_lt := c.isLt
        omega
      change Real.relu ((∑ c : Fin (Ψ.widths i0.castSucc), Ψ.weights i0 j c * t) +
          Ψ.biases i0 j) = Real.relu (Ψ.weights i0 j c0 * t + Ψ.biases i0 j)
      rw [hsum0]
    simp only [Matrix.mulVec, dotProduct]
    change (∑ j : Fin w,
        Ψ.weights i1 r0 j * (Ψ.toMLPSpec Real.relu).evalPrefix (Ψ.toParameters Real.relu)
          ((fun _ ↦ t) ∘ Fin.cast Ψ.h0) ⟨1, hk1_2⟩ j) + Ψ.biases i1 r0 = _
    simp_rw [hhid]
  rw [heval x, heval y, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have htri :
      |∑ j : Fin w, Ψ.weights i1 r0 j *
          (Real.relu (Ψ.weights i0 j c0 * x + Ψ.biases i0 j) -
           Real.relu (Ψ.weights i0 j c0 * y + Ψ.biases i0 j))| ≤
        ∑ j : Fin w, |Ψ.weights i1 r0 j| * |Ψ.weights i0 j c0| * |x - y| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hlin : (Ψ.weights i0 j c0 * x + Ψ.biases i0 j) -
        (Ψ.weights i0 j c0 * y + Ψ.biases i0 j) = Ψ.weights i0 j c0 * (x - y) := by ring
    exact (abs_relu_sub_relu_le _ _).trans_eq (by rw [hlin, abs_mul])
  let S : Finset (Fin w) :=
    Finset.univ.filter fun j ↦ Ψ.weights i1 r0 j ≠ 0 ∧ Ψ.weights i0 j c0 ≠ 0
  have hsum_filter :
      (∑ j : Fin w, |Ψ.weights i1 r0 j| * |Ψ.weights i0 j c0| * |x - y|) =
        ∑ j ∈ S, |Ψ.weights i1 r0 j| * |Ψ.weights i0 j c0| * |x - y| := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjS ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hjS
    rcases hjS with h1 | h0
    · simp [h1]
    · simp [h0]
  have hsum_bound :
      (∑ j ∈ S, |Ψ.weights i1 r0 j| * |Ψ.weights i0 j c0| * |x - y|) ≤
        (S.card : ℝ) * Ψ.weightBound ^ 2 * |x - y| := by
    rw [mul_assoc (S.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [sq]
    exact mul_le_mul (Ψ.abs_weight_le_weightBound i1 r0 j)
      (Ψ.abs_weight_le_weightBound i0 j c0) (abs_nonneg _) Ψ.weightBound_nonneg
  have hcard1 : S.card ≤ NeuralNet.nonZeroMatrixCount (Ψ.weights i1) := by
    change S.card ≤ (Finset.univ.filter fun p : Fin _ × Fin _ ↦ Ψ.weights i1 p.1 p.2 ≠ 0).card
    refine Finset.card_le_card_of_injOn (fun j ↦ (r0, j)) (fun j hj ↦ ?_)
      fun _ _ _ _ h ↦ (Prod.mk.inj h).2
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.1
  have hcard0 : S.card ≤ NeuralNet.nonZeroMatrixCount (Ψ.weights i0) := by
    change S.card ≤ (Finset.univ.filter fun p : Fin _ × Fin _ ↦ Ψ.weights i0 p.1 p.2 ≠ 0).card
    refine Finset.card_le_card_of_injOn (fun j ↦ (j, c0)) (fun j hj ↦ ?_)
      fun _ _ _ _ h ↦ (Prod.mk.inj h).1
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  have hne01 : i0 ≠ i1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hconn_ge :
      NeuralNet.nonZeroMatrixCount (Ψ.weights i0) +
        NeuralNet.nonZeroMatrixCount (Ψ.weights i1) ≤ Ψ.connectivity := by
    rw [NeuralNet.connectivity_def]
    have hsum_le := Finset.sum_le_sum_of_subset
      (f := fun i : Fin Ψ.depth ↦
        NeuralNet.nonZeroMatrixCount (Ψ.weights i) + NeuralNet.nonZeroVecCount (Ψ.biases i))
      (Finset.subset_univ ({i0, i1} : Finset (Fin Ψ.depth)))
    rw [Finset.sum_pair hne01] at hsum_le
    omega
  have hcard_real : (S.card : ℝ) ≤ ((Ψ.connectivity / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : S.card ≤ Ψ.connectivity / 2)
  refine (hsum_filter ▸ htri).trans (hsum_bound.trans ?_)
  rw [mul_assoc (S.card : ℝ), mul_assoc ((Ψ.connectivity / 2 : ℕ) : ℝ)]
  exact mul_le_mul_of_nonneg_right hcard_real (mul_nonneg (sq_nonneg _) (abs_nonneg _))

/-- Counterexample showing that even for `n = 1` and matching depth `L = Φ.depth = 2`, a network
realizing `a • R_ρ(Φ)` cannot always satisfy both `M(Ψ) ≤ 2 * (M(Φ) + L(Φ))` and
`B(Ψ) ≤ |a| * max {1, B(Φ)}`. -/
theorem nn_lincomb_joint_counterexample :
    ¬ ∃ Ψ : NeuralNet 1 1,
      Ψ.depth = 2 ∧
      Ψ.connectivity ≤ 2 * (sharpReLUNet.connectivity + sharpReLUNet.depth) ∧
      Ψ.weightBound ≤ |(1 / 10 : ℝ)| * max 1 sharpReLUNet.weightBound ∧
      ∀ x : Fin 1 → ℝ,
        Ψ.realize Real.relu x = (1 / 10 : ℝ) • sharpReLUNet.realize Real.relu x := by
  rintro ⟨Ψ, hdepth, hconn, hbound, hreal⟩
  rw [sharpReLUNet_connectivity, sharpReLUNet_depth] at hconn
  rw [sharpReLUNet_weightBound] at hbound
  have hconn10 : Ψ.connectivity ≤ 10 := by omega
  have hbound1 : Ψ.weightBound ≤ 1 := by norm_num at hbound; exact hbound
  have hlip := depth_two_realizeScalar_lipschitz Ψ hdepth 2 1
  have hdiv : ((Ψ.connectivity / 2 : ℕ) : ℝ) ≤ 5 := by
    exact_mod_cast (by omega : Ψ.connectivity / 2 ≤ 5)
  have hsq : Ψ.weightBound ^ 2 ≤ 1 := by
    have h0 : 0 ≤ Ψ.weightBound := Ψ.weightBound_nonneg
    nlinarith
  have hdiff_le : |Ψ.realizeScalar Real.relu 2 - Ψ.realizeScalar Real.relu 1| ≤ 5 := by
    rw [show |(2 : ℝ) - 1| = 1 from by norm_num, mul_one] at hlip
    have h5 : ((Ψ.connectivity / 2 : ℕ) : ℝ) * Ψ.weightBound ^ 2 ≤ 5 * 1 :=
      mul_le_mul hdiv hsq (sq_nonneg _) (by norm_num)
    linarith
  have hval : ∀ t : ℝ, Ψ.realizeScalar Real.relu t =
      (1 / 10 : ℝ) * (10 * Real.relu (10 * t - 10)) := fun t ↦ by
    rw [NeuralNet.realizeScalar_def, hreal (fun _ ↦ t), Pi.smul_apply, smul_eq_mul,
      show sharpReLUNet.realize Real.relu (fun _ ↦ t) 0 =
        sharpReLUNet.realizeScalar Real.relu t from rfl, sharpReLUNet_realizeScalar]
  rw [hval 2, hval 1, Real.relu_def, Real.relu_def] at hdiff_le
  norm_num [max_eq_right, max_eq_left] at hdiff_le

end Papers.arxiv_2606_08727
