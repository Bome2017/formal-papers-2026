module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala,
   "Universal approximation of continuous maps between topological vector spaces",
   arXiv:2609.07942 (v2), https://arxiv.org/abs/2609.07942v2. Original paper copyright (c) 2026
   Emanuele Zappala, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import Mathlib.Topology.TietzeExtension
import TauCeti.Geometry.Neuromanifold.MLP.Linear

/-!
# Euclidean Feed-Forward Neural Networks and Finite-Dimensional Coordinate Bridges

Vector-valued feed-forward neural networks (multilayer perceptrons)
$f_{n,m} : \mathbb{R}^n \to \mathbb{R}^m$ (`EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`),
Euclidean universal approximation on compact sets, and linear homeomorphism coordinate bridges for
finite-dimensional subspaces of topological vector spaces, supporting the universal approximation
theorems of Emanuele Zappala, *Universal approximation of continuous maps between topological
vector spaces* (`arXiv:2609.07942v2`).

## Main declarations

* `Papers.arxiv_2609_07942.feedForwardMLPSpec`,
  `Papers.arxiv_2609_07942.FeedForwardNet`: concrete multilayer perceptron carrier on
  `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` with at least one hidden layer
  (`hiddenDepth + 1` hidden layers), built on `TauCeti.Neuromanifold.MLPSpec ℝ (hiddenDepth + 2)`.
* `Papers.arxiv_2609_07942.FeedForwardNet.toMLPSpec`,
  `Papers.arxiv_2609_07942.FeedForwardNet.eval`,
  `Papers.arxiv_2609_07942.FeedForwardNet.twoLayer`,
  `Papers.arxiv_2609_07942.FeedForwardNet.ofCoordRidge`,
  `Papers.arxiv_2609_07942.FeedForwardNet.continuous_eval`,
  `Papers.arxiv_2609_07942.FeedForwardNet.continuous_symm_comp`,
  `Papers.arxiv_2609_07942.FeedForwardNet.eval_const_activation`: realization bridges,
  single-hidden-layer constructors, global continuity on $\mathbb{R}^n$ and under TVS coordinate
  charts, and constant-activation collapse.
* `Papers.arxiv_2609_07942.exists_twoLayer_feedForwardNet_subtype_norm_sub_lt`,
  `Papers.arxiv_2609_07942.exists_twoLayer_feedForwardNet_norm_sub_lt`,
  `Papers.arxiv_2609_07942.exists_feedForwardNet_norm_sub_lt`: Pinkus (1999) vector-valued
  Euclidean universal approximation on compact sets $C \subseteq \mathbb{R}^n$ for continuous
  bounded non-constant activations.
* `Papers.arxiv_2609_07942.exists_feedForwardNet_tanh_norm_sub_lt`,
  `Papers.arxiv_2609_07942.exists_feedForwardNet_relu_norm_sub_lt`: unconditional
  specializations to `Real.tanh` and `Real.relu`.
* `Papers.arxiv_2609_07942.not_exists_feedForwardNet_id_norm_sub_lt_abs`,
  `Papers.arxiv_2609_07942.not_exists_feedForwardNet_const_norm_sub_lt`: hypothesis-sharpness
  counterexamples for identity (affine) and constant activations across arbitrary depths and widths.
* `Papers.arxiv_2609_07942.continuousLinearEquivEuclideanSpace`,
  `Papers.arxiv_2609_07942.nonempty_continuousLinearEquiv_euclideanSpace_iff`,
  `Papers.arxiv_2609_07942.exists_pos_norm_sub_lt_mem_of_nhds_zero`,
  `Papers.arxiv_2609_07942.exists_feedForwardNet_sub_symm_mem_of_isCompact`,
  `Papers.arxiv_2609_07942.exists_feedForwardNet_tanh_sub_symm_mem_of_isCompact`,
  `Papers.arxiv_2609_07942.exists_feedForwardNet_relu_sub_symm_mem_of_isCompact`: Rudin linear
  homeomorphisms $\varphi_k : E_k \xrightarrow{\sim} \mathbb{R}^k$ for finite-dimensional subspaces
  of Hausdorff real topological vector spaces, uniform zero-neighborhood transfer along $\varphi_m$,
  and finite-dimensional subspace approximation bridges.

## Source correspondence

* `arXiv:2609.07942v2` (`universal_tvs_v2.tex`):
  - Section 3 (`thm:Universal`, `thm:Universal_no-paracompact`) and Section 4 (`thm:Universal_NLC`):
    linear homeomorphisms $\varphi_k : E_k \to \mathbb{R}^k$ via Rudin (1991, Theorem 1.21),
    uniform neighborhood transfer $\varphi_m^{-1}(w_1) - \varphi_m^{-1}(w_2) \in V$ for
    $\|w_1 - w_2\| < \varepsilon$ in the Euclidean norm of $\mathbb{R}^m$, and uniform Euclidean
    approximation $\|F_{n,m}(u) - f_{n,m}(u)\| < \varepsilon$ on compact subsets of $\mathbb{R}^n$
    via Pinkus (1999).
  - Section 3 remarks following `thm:Universal`: global definition and continuity of standard
    feed-forward neural networks $f_{n,m}$ on $\mathbb{R}^n$ and of the composite approximator
    $\varphi_m^{-1} \circ f_{n,m} \circ \varphi_n \circ P_X$ on $X$.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Matrix Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2609_07942

open TauCeti.Neuromanifold

/-! ### 1. Euclidean Feed-Forward Multilayer Perceptrons -/

/-- Underlying `MLPSpec ℝ (hiddenDepth + 2)` of a feed-forward neural network from `ℝ^n` to `ℝ^m`
with `hiddenDepth + 1` hidden layers of widths `hiddenWidth` and scalar activation `σ`. Its body is
exposed so dependent parameter types compute concrete widths in single-hidden-layer constructors. -/
def feedForwardMLPSpec (σ : ℝ → ℝ) (n m : ℕ) {hiddenDepth : ℕ}
    (hiddenWidth : Fin (hiddenDepth + 1) → ℕ) : MLPSpec ℝ (hiddenDepth + 2) where
  width := Fin.cons n (Fin.snoc hiddenWidth m)
  activation _ := σ

/-- Definitional unfolding of `feedForwardMLPSpec`. -/
theorem feedForwardMLPSpec_def (σ : ℝ → ℝ) (n m : ℕ) {hiddenDepth : ℕ}
    (hiddenWidth : Fin (hiddenDepth + 1) → ℕ) :
    feedForwardMLPSpec σ n m hiddenWidth =
      { width := Fin.cons n (Fin.snoc hiddenWidth m), activation := fun _ ↦ σ } := by rfl

@[simp, grind =]
theorem feedForwardMLPSpec_width_zero (σ : ℝ → ℝ) (n m : ℕ) {hiddenDepth : ℕ}
    (hiddenWidth : Fin (hiddenDepth + 1) → ℕ) :
    (feedForwardMLPSpec σ n m hiddenWidth).width 0 = n := by rfl

@[simp, grind =]
theorem feedForwardMLPSpec_width_succ_castSucc (σ : ℝ → ℝ) (n m : ℕ) {hiddenDepth : ℕ}
    (hiddenWidth : Fin (hiddenDepth + 1) → ℕ) (i : Fin (hiddenDepth + 1)) :
    (feedForwardMLPSpec σ n m hiddenWidth).width i.castSucc.succ = hiddenWidth i := by
  simp [feedForwardMLPSpec]

@[simp, grind =]
theorem feedForwardMLPSpec_width_last (σ : ℝ → ℝ) (n m : ℕ) {hiddenDepth : ℕ}
    (hiddenWidth : Fin (hiddenDepth + 1) → ℕ) :
    (feedForwardMLPSpec σ n m hiddenWidth).width (Fin.last (hiddenDepth + 2)) = m := by
  rw [← Fin.succ_last]
  simp [feedForwardMLPSpec]

@[simp, grind =]
theorem feedForwardMLPSpec_activation (σ : ℝ → ℝ) (n m : ℕ) {hiddenDepth : ℕ}
    (hiddenWidth : Fin (hiddenDepth + 1) → ℕ) (j : Fin (hiddenDepth + 1)) :
    (feedForwardMLPSpec σ n m hiddenWidth).activation j = σ := by rfl

/-- A standard feed-forward neural network (multilayer perceptron) `f : ℝ^n → ℝ^m`
(`EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`) with scalar activation `σ : ℝ → ℝ`,
`hiddenDepth + 1 ≥ 1` hidden layers of widths `hiddenWidth`, and affine layer parameters `params`
on the underlying `TauCeti.Neuromanifold.MLPSpec`. -/
structure FeedForwardNet (σ : ℝ → ℝ) (n m : ℕ) where
  /-- Number of additional hidden layers beyond the first (`hiddenDepth = 0` gives a standard
  two-layer / single-hidden-layer network; in general there are `hiddenDepth + 1` hidden layers). -/
  hiddenDepth : ℕ
  /-- Widths of the `hiddenDepth + 1` hidden layers. -/
  hiddenWidth : Fin (hiddenDepth + 1) → ℕ
  /-- Layer weights and biases for `feedForwardMLPSpec σ n m hiddenWidth`. -/
  params : (feedForwardMLPSpec σ n m hiddenWidth).Parameters

namespace FeedForwardNet

variable {σ : ℝ → ℝ} {n m : ℕ}

/-- Underlying `MLPSpec ℝ (f.hiddenDepth + 2)` of a feed-forward network `f`. -/
abbrev toMLPSpec (f : FeedForwardNet σ n m) : MLPSpec ℝ (f.hiddenDepth + 2) :=
  feedForwardMLPSpec σ n m f.hiddenWidth

/-- Definitional unfolding of `FeedForwardNet.toMLPSpec`. -/
theorem toMLPSpec_def (f : FeedForwardNet σ n m) :
    f.toMLPSpec = feedForwardMLPSpec σ n m f.hiddenWidth := by rfl

/-- Input width of `f.toMLPSpec` is `n`. -/
theorem toMLPSpec_width_zero (f : FeedForwardNet σ n m) :
    f.toMLPSpec.width 0 = n := by rfl

/-- Output width of `f.toMLPSpec` is `m`. -/
theorem toMLPSpec_width_last (f : FeedForwardNet σ n m) :
    f.toMLPSpec.width (Fin.last (f.hiddenDepth + 2)) = m :=
  feedForwardMLPSpec_width_last σ n m f.hiddenWidth

/-- Every hidden layer of `f.toMLPSpec` uses the scalar activation `σ`. -/
theorem toMLPSpec_activation (f : FeedForwardNet σ n m) (j : Fin (f.hiddenDepth + 1)) :
    f.toMLPSpec.activation j = σ := by rfl

/-- Evaluate a feed-forward neural network `f` on `x ∈ ℝ^n`, producing a vector in
`EuclideanSpace ℝ (Fin m)` via `MLPSpec.realize`. -/
def eval (f : FeedForwardNet σ n m) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦
    f.toMLPSpec.realize f.params x.ofLp (Fin.cast f.toMLPSpec_width_last.symm j)

/-- Definitional unfolding of `FeedForwardNet.eval`. -/
theorem eval_def (f : FeedForwardNet σ n m) (x : EuclideanSpace ℝ (Fin n)) :
    f.eval x = WithLp.toLp 2 fun j : Fin m ↦
      f.toMLPSpec.realize f.params x.ofLp (Fin.cast f.toMLPSpec_width_last.symm j) := by rfl

/-- Coercion of a feed-forward neural network to its global map
`EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`. -/
instance instCoeFun :
    CoeFun (FeedForwardNet σ n m) (fun _ ↦ EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :=
  ⟨eval⟩

/-- Zero-parameter network of hidden depth `0` and hidden width `0`, witnessing inhabitation of
`FeedForwardNet σ n m` for all `σ`, `n`, and `m`. -/
instance instInhabited : Inhabited (FeedForwardNet σ n m) :=
  ⟨{ hiddenDepth := 0
     hiddenWidth := fun _ ↦ 0
     params := Fin.cons (0, 0) (Fin.cons (0, 0) (fun i ↦ i.elim0)) }⟩

@[grind =]
theorem ofLp_eval_apply (f : FeedForwardNet σ n m) (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    (f x).ofLp j =
      f.toMLPSpec.realize f.params x.ofLp (Fin.cast f.toMLPSpec_width_last.symm j) := by rfl

/-- Coordinatewise agreement between `f.toMLPSpec.realize` and Euclidean evaluation `(f x).ofLp`. -/
theorem toMLPSpec_realize_apply (f : FeedForwardNet σ n m) (x : EuclideanSpace ℝ (Fin n))
    (k : Fin (f.toMLPSpec.width (Fin.last (f.hiddenDepth + 2)))) :
    f.toMLPSpec.realize f.params x.ofLp k = (f x).ofLp (Fin.cast f.toMLPSpec_width_last k) := by
  simp [ofLp_eval_apply]

/-- Construct a two-layer (single-hidden-layer, `hiddenDepth = 0`) feed-forward neural network of
hidden width `N` with hidden weights `W₁`, hidden biases `b₁`, output weights `W₂`, and output
biases `b₂`. -/
def twoLayer (σ : ℝ → ℝ) {n N m : ℕ}
    (W₁ : Matrix (Fin N) (Fin n) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) : FeedForwardNet σ n m where
  hiddenDepth := 0
  hiddenWidth _ := N
  params := Fin.cons (W₁, b₁) (Fin.cons (W₂, b₂) (fun i ↦ i.elim0))

/-- Definitional unfolding of `FeedForwardNet.twoLayer`. -/
theorem twoLayer_def (σ : ℝ → ℝ) {n N m : ℕ}
    (W₁ : Matrix (Fin N) (Fin n) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) :
    twoLayer σ W₁ b₁ W₂ b₂ =
      { hiddenDepth := 0
        hiddenWidth := fun _ ↦ N
        params := Fin.cons (W₁, b₁) (Fin.cons (W₂, b₂) (fun i ↦ i.elim0)) } := by rfl

@[simp, grind =]
theorem twoLayer_hiddenDepth (σ : ℝ → ℝ) {n N m : ℕ}
    (W₁ : Matrix (Fin N) (Fin n) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) :
    (twoLayer σ W₁ b₁ W₂ b₂).hiddenDepth = 0 := by rfl

@[simp, grind =]
theorem twoLayer_hiddenWidth (σ : ℝ → ℝ) {n N m : ℕ}
    (W₁ : Matrix (Fin N) (Fin n) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) :
    (twoLayer σ W₁ b₁ W₂ b₂).hiddenWidth = fun _ ↦ N := by rfl

@[simp, grind =]
theorem twoLayer_eval (σ : ℝ → ℝ) {n N m : ℕ}
    (W₁ : Matrix (Fin N) (Fin n) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (twoLayer σ W₁ b₁ W₂ b₂) x =
      WithLp.toLp 2 (W₂ *ᵥ (fun j : Fin N ↦ σ ((W₁ *ᵥ x.ofLp) j + b₁ j)) + b₂) := by
  let A : MLPSpec ℝ 2 := feedForwardMLPSpec σ n m (fun _ : Fin 1 ↦ N)
  let θ : A.Parameters := Fin.cons (W₁, b₁) (Fin.cons (W₂, b₂) (fun k ↦ k.elim0))
  have hsucc := A.realize_succ θ x.ofLp
  have hev := A.evalPrefix_succ θ x.ofLp (0 : Fin 1).castSucc
  have hact := A.layerActivation_castSucc (0 : Fin 1)
  have hz := A.evalPrefix_zero θ x.ofLp
  have hstep : A.evalPrefix θ x.ofLp (Fin.last 1 : Fin 2).castSucc =
      fun j : Fin N ↦ σ ((W₁ *ᵥ x.ofLp) j + b₁ j) :=
    hev.trans (funext fun j ↦
      (congrFun hact _).trans (congrArg σ (congrArg (fun v ↦ (W₁ *ᵥ v) j + b₁ j) hz)))
  ext i
  rw [ofLp_eval_apply]
  exact (congrFun hsucc i).trans (congrFun (congrArg (fun v ↦ W₂ *ᵥ v + b₂) hstep) i)

/-- Assemble `m` scalar width-`N` ridge networks with coefficients `c`, directions `w`, hidden
biases `b`, and output biases `bias` into a single two-layer `FeedForwardNet σ n m` of hidden width
`m * N`. -/
def ofCoordRidge (σ : ℝ → ℝ) {n m N : ℕ}
    (c : Fin m → Fin N → ℝ) (w : Fin m → Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin m → Fin N → ℝ) (bias : Fin m → ℝ) : FeedForwardNet σ n m :=
  twoLayer σ
    (Matrix.of fun (q : Fin (m * N)) (k : Fin n) ↦
      (w (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).ofLp k)
    (fun q : Fin (m * N) ↦ b (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
    (Matrix.of fun (i : Fin m) (q : Fin (m * N)) ↦
      if i = (finProdFinEquiv.symm q).1 then
        c (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
      else 0)
    bias

/-- Definitional unfolding of `FeedForwardNet.ofCoordRidge`. -/
theorem ofCoordRidge_def (σ : ℝ → ℝ) {n m N : ℕ}
    (c : Fin m → Fin N → ℝ) (w : Fin m → Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin m → Fin N → ℝ) (bias : Fin m → ℝ) :
    ofCoordRidge σ c w b bias =
      twoLayer σ
        (Matrix.of fun (q : Fin (m * N)) (k : Fin n) ↦
          (w (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).ofLp k)
        (fun q : Fin (m * N) ↦ b (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
        (Matrix.of fun (i : Fin m) (q : Fin (m * N)) ↦
          if i = (finProdFinEquiv.symm q).1 then
            c (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
          else 0)
        bias := by rfl

@[simp, grind =]
theorem ofCoordRidge_hiddenDepth (σ : ℝ → ℝ) {n m N : ℕ}
    (c : Fin m → Fin N → ℝ) (w : Fin m → Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin m → Fin N → ℝ) (bias : Fin m → ℝ) :
    (ofCoordRidge σ c w b bias).hiddenDepth = 0 := by rfl

@[simp, grind =]
theorem ofLp_ofCoordRidge_apply (σ : ℝ → ℝ) {n m N : ℕ}
    (c : Fin m → Fin N → ℝ) (w : Fin m → Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin m → Fin N → ℝ) (bias : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ((ofCoordRidge σ c w b bias) x).ofLp i =
      bias i + ∑ r : Fin N, c i r * σ (⟪w i r, x⟫ + b i r) := by
  have hinner : ∀ (u : EuclideanSpace ℝ (Fin n)),
      (∑ k : Fin n, u.ofLp k * x.ofLp k) = ⟪u, x⟫ := fun u ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [ofCoordRidge_def, twoLayer_eval]
  simp only [Pi.add_apply, mulVec, dotProduct, of_apply]
  rw [add_comm _ (bias i)]
  congr 1
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, hinner, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma continuous_mlp_evalPrefix {L : ℕ} (A : MLPSpec ℝ L)
    (hA : ∀ j, Continuous (A.activation j)) (θ : A.Parameters) :
    ∀ i : Fin (L + 1), Continuous (fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x i) := by
  intro i
  induction i using Fin.induction with
  | zero =>
    have heq : (fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x 0) = fun x ↦ x :=
      funext fun x ↦ A.evalPrefix_zero θ x
    rw [heq]
    exact continuous_id
  | succ i ih =>
    have hact : Continuous (A.layerActivation i) := by
      by_cases hi : i.val + 1 < L
      · rw [A.layerActivation_of_lt i hi]
        exact hA ⟨i.val, by omega⟩
      · rw [A.layerActivation_of_val_add_one_eq i (by omega)]
        exact continuous_id
    have heq : (fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x i.succ) =
        fun x j ↦ A.layerActivation i (((θ i).1 *ᵥ A.evalPrefix θ x i.castSucc) j + (θ i).2 j) :=
      funext fun x ↦ A.evalPrefix_succ θ x i
    rw [heq]
    refine continuous_pi fun j ↦ hact.comp ?_
    simp only [mulVec, dotProduct]
    fun_prop

/-- Every standard feed-forward neural network with a continuous scalar activation `σ` is globally
continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_eval (hσ : Continuous σ) (f : FeedForwardNet σ n m) : Continuous f.eval := by
  have hreal : Continuous (fun x ↦ f.toMLPSpec.realize f.params x) := by
    have heq : (fun x ↦ f.toMLPSpec.realize f.params x) =
        fun x ↦ f.toMLPSpec.evalPrefix f.params x (Fin.last (f.hiddenDepth + 2)) :=
      funext fun x ↦ f.toMLPSpec.realize_def f.params x
    rw [heq]
    exact continuous_mlp_evalPrefix f.toMLPSpec (fun _ ↦ hσ) f.params (Fin.last (f.hiddenDepth + 2))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  exact ((continuous_apply _).comp hreal).comp (PiLp.continuous_ofLp 2 _)

/-- When `σ` is continuous and `P : X → E₁` is continuous on a topological space `X`, the
composite TVS approximator `x ↦ (φ₂.symm (f (φ₁ (P x))) : Y)` is globally continuous on `X`. -/
theorem continuous_symm_comp {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {E₁ : Submodule ℝ X} {E₂ : Submodule ℝ Y}
    (φ₁ : E₁ ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ₂ : E₂ ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    {P : X → E₁} (hP : Continuous P) (hσ : Continuous σ) (f : FeedForwardNet σ n m) :
    Continuous (fun x : X ↦ (φ₂.symm (f (φ₁ (P x))) : Y)) :=
  continuous_subtype_val.comp
    (φ₂.symm.continuous.comp ((f.continuous_eval hσ).comp (φ₁.continuous.comp hP)))

/-- Because every `FeedForwardNet` has at least one hidden layer (`hiddenDepth + 1 ≥ 1`), a
constant activation `fun _ ↦ c` forces every network of any depth or width to be constant. -/
theorem eval_const_activation (c : ℝ) (f : FeedForwardNet (fun _ ↦ c) n m)
    (x : EuclideanSpace ℝ (Fin n)) : f x = f 0 := by
  have hr1 := f.toMLPSpec.realize_def f.params x.ofLp
  have hr2 := f.toMLPSpec.realize_def f.params (0 : EuclideanSpace ℝ (Fin n)).ofLp
  have hs1 := f.toMLPSpec.evalPrefix_succ f.params x.ofLp (0 : Fin (f.hiddenDepth + 1)).castSucc
  have hs2 := f.toMLPSpec.evalPrefix_succ f.params (0 : EuclideanSpace ℝ (Fin n)).ofLp
    (0 : Fin (f.hiddenDepth + 1)).castSucc
  have hact := f.toMLPSpec.layerActivation_castSucc (0 : Fin (f.hiddenDepth + 1))
  have h1 : f.toMLPSpec.evalPrefix f.params x.ofLp ((0 : Fin (f.hiddenDepth + 1)).castSucc).succ =
      f.toMLPSpec.evalPrefix f.params (0 : EuclideanSpace ℝ (Fin n)).ofLp
        ((0 : Fin (f.hiddenDepth + 1)).castSucc).succ := by
    rw [hs1, hs2, hact]
    rfl
  have hlast := f.toMLPSpec.evalPrefix_congr_of_le h1 (fun _ _ ↦ rfl)
    (show ((0 : Fin (f.hiddenDepth + 1)).castSucc).succ ≤ Fin.last (f.hiddenDepth + 2) by
      rw [Fin.le_def]
      simp)
  ext j
  rw [ofLp_eval_apply, ofLp_eval_apply, hr1, hr2, hlast]

end FeedForwardNet

/-! ### 2. Pinkus (1999) Vector-Valued Euclidean Universal Approximation -/

private lemma euclidean_norm_lt_of_forall_abs_lt {m : ℕ} {v : EuclideanSpace ℝ (Fin m)} {ε : ℝ}
    (hε : 0 < ε) (hv : ∀ i : Fin m, |v.ofLp i| < ε / ((m : ℝ) + 1)) : ‖v‖ < ε := by
  set δ : ℝ := ε / ((m : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (Nat.cast_add_one_pos m)
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hε]
  have hsum : (∑ i : Fin m, ‖v.ofLp i‖ ^ 2) ≤ (m : ℝ) * δ ^ 2 := by
    calc (∑ i : Fin m, ‖v.ofLp i‖ ^ 2)
        ≤ ∑ _i : Fin m, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hv i).le 2
      _ = (m : ℝ) * δ ^ 2 := by simp [nsmul_eq_mul]
  have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.le_mul_self m
  have hmδ_lt : (m : ℝ) * δ < ε := by
    calc (m : ℝ) * δ < ((m : ℝ) + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
      _ = ε := mul_div_cancel₀ ε (Nat.cast_add_one_pos m).ne'
  calc (∑ i : Fin m, ‖v.ofLp i‖ ^ 2)
      ≤ (m : ℝ) * δ ^ 2 := hsum
    _ ≤ (m : ℝ) ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right hm_sq (sq_nonneg δ)
    _ = ((m : ℝ) * δ) ^ 2 := (mul_pow _ _ 2).symm
    _ < ε ^ 2 := pow_lt_pow_left₀ hmδ_lt (mul_nonneg (Nat.cast_nonneg m) hδ.le) two_ne_zero

/-- Vector-valued Euclidean universal approximation on a compact subset `C ⊆ ℝ^n` for continuous
maps `F : C → ℝ^m` defined on the subtype `C`, producing a single-hidden-layer (`hiddenDepth = 0`)
feed-forward network for any continuous bounded non-constant activation `σ`. -/
theorem exists_twoLayer_feedForwardNet_subtype_norm_sub_lt {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {n m : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    {F : C → EuclideanSpace ℝ (Fin m)} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : FeedForwardNet σ n m, f.hiddenDepth = 0 ∧ ∀ u : C, ‖F u - f u.1‖ < ε := by
  set δ : ℝ := ε / ((m : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (Nat.cast_add_one_pos m)
  have hcoord : ∀ i : Fin m, ∃ (N : ℕ) (P : ShallowNetwork.Params n N),
      ∀ u : C, |(F u).ofLp i - ShallowNetwork.eval σ P u.1| < δ := by
    intro i
    let fi : C(C, ℝ) := ⟨fun u : C ↦ (F u).ofLp i,
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp hF⟩
    obtain ⟨gi, hgi⟩ := fi.exists_restrict_eq hC.isClosed
    obtain ⟨N, P, hP⟩ := ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt (k := 0)
      (contDiff_zero.mpr hσ) hbdd hnc hC (contDiff_zero.mpr gi.continuous) hδ
    refine ⟨N, P, fun u ↦ ?_⟩
    have hu := hP 0 le_rfl u.1 u.2
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_sub_comm] at hu
    have hgu : gi u.1 = (F u).ofLp i := congr($hgi u)
    rwa [hgu] at hu
  choose N P hP using hcoord
  let Nmax : ℕ := Finset.univ.sup N
  let Q : Fin m → ShallowNetwork.Params n Nmax := fun i ↦ (P i).pad Nmax
  let f : FeedForwardNet σ n m :=
    FeedForwardNet.ofCoordRidge σ (fun i ↦ (Q i).weights) (fun i ↦ (Q i).dirs)
      (fun i ↦ (Q i).biases) 0
  refine ⟨f, FeedForwardNet.ofCoordRidge_hiddenDepth ..,
    fun u ↦ euclidean_norm_lt_of_forall_abs_lt hε fun i ↦ ?_⟩
  have heval : (f u.1).ofLp i = ShallowNetwork.eval σ (P i) u.1 := by
    rw [FeedForwardNet.ofLp_ofCoordRidge_apply, Pi.zero_apply, zero_add,
      ← ShallowNetwork.eval_pad σ (P i) (Finset.le_sup (Finset.mem_univ i)) u.1,
      ShallowNetwork.eval_def]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [ShallowNetwork.ridgeAtom_def]
  rw [WithLp.ofLp_sub, Pi.sub_apply, heval]
  exact hP i u

/-- Vector-valued Euclidean universal approximation on a compact set `C ⊆ ℝ^n` by a two-layer
(`hiddenDepth = 0`, single-hidden-layer) feed-forward network for any continuous bounded
non-constant scalar activation `σ`. -/
theorem exists_twoLayer_feedForwardNet_norm_sub_lt {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {n m : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : ContinuousOn F C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : FeedForwardNet σ n m, f.hiddenDepth = 0 ∧ ∀ u ∈ C, ‖F u - f u‖ < ε := by
  obtain ⟨f, hdepth, hf⟩ := exists_twoLayer_feedForwardNet_subtype_norm_sub_lt hσ hbdd hnc hC
    (continuousOn_iff_continuous_domRestrict.mp hF) hε
  exact ⟨f, hdepth, fun u hu ↦ hf ⟨u, hu⟩⟩

/-- Vector-valued Euclidean universal approximation on a compact set `C ⊆ ℝ^n` by a feed-forward
neural network `f : FeedForwardNet σ n m` for any continuous bounded non-constant activation `σ`. -/
theorem exists_feedForwardNet_norm_sub_lt {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {n m : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : ContinuousOn F C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : FeedForwardNet σ n m, ∀ u ∈ C, ‖F u - f u‖ < ε := by
  obtain ⟨f, _, hf⟩ := exists_twoLayer_feedForwardNet_norm_sub_lt hσ hbdd hnc hC hF hε
  exact ⟨f, hf⟩

/-- Unconditional vector-valued Euclidean universal approximation on a compact set `C ⊆ ℝ^n` for
feed-forward neural networks with hyperbolic tangent activation `Real.tanh`. -/
theorem exists_feedForwardNet_tanh_norm_sub_lt {n m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : ContinuousOn F C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : FeedForwardNet Real.tanh n m, ∀ u ∈ C, ‖F u - f u‖ < ε :=
  exists_feedForwardNet_norm_sub_lt ShallowNetwork.contDiff_tanh.continuous
    ⟨1, ShallowNetwork.abs_tanh_le_one⟩ ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩ hC hF hε

/-- Unconditional vector-valued Euclidean universal approximation on a compact set `C ⊆ ℝ^n` for
feed-forward neural networks with rectified linear unit activation `Real.relu`. -/
theorem exists_feedForwardNet_relu_norm_sub_lt {n m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : ContinuousOn F C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : FeedForwardNet Real.relu n m, ∀ u ∈ C, ‖F u - f u‖ < ε := by
  set δ : ℝ := ε / ((m : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (Nat.cast_add_one_pos m)
  have hcoord : ∀ i : Fin m, ∃ (N : ℕ) (c : Fin N → ℝ)
      (w : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (bias : ℝ),
      ∀ u ∈ C, |(F u).ofLp i - Real.reluRidgeNet c w b bias u| < δ := fun i ↦
    Real.exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact hC
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hF) hδ
  choose N c w b bias hbd using hcoord
  let Nmax : ℕ := Finset.univ.sup N
  let cPad : Fin m → Fin Nmax → ℝ := fun i q ↦ if h : q.val < N i then c i ⟨q.val, h⟩ else 0
  let wPad : Fin m → Fin Nmax → EuclideanSpace ℝ (Fin n) := fun i q ↦
    if h : q.val < N i then w i ⟨q.val, h⟩ else 0
  let bPad : Fin m → Fin Nmax → ℝ := fun i q ↦ if h : q.val < N i then b i ⟨q.val, h⟩ else 0
  let f : FeedForwardNet Real.relu n m := FeedForwardNet.ofCoordRidge Real.relu cPad wPad bPad bias
  refine ⟨f, fun u hu ↦ euclidean_norm_lt_of_forall_abs_lt hε fun i ↦ ?_⟩
  have hpad_eq : (f u).ofLp i = Real.reluRidgeNet (c i) (w i) (b i) (bias i) u := by
    rw [FeedForwardNet.ofLp_ofCoordRidge_apply, Real.reluRidgeNet_def]
    congr 1
    have hle : N i ≤ Nmax := Finset.le_sup (Finset.mem_univ i)
    have hsub :
        (∑ q ∈ Finset.univ.map (Fin.castLEEmb hle),
          cPad i q * Real.relu (⟪wPad i q, u⟫ + bPad i q)) =
        ∑ q : Fin Nmax, cPad i q * Real.relu (⟪wPad i q, u⟫ + bPad i q) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
      have hge : N i ≤ q.val := by
        by_contra hlt
        push Not at hlt
        exact hq (Finset.mem_map.mpr ⟨⟨q.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [cPad, not_lt.mpr hge]
    rw [← hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change cPad i (Fin.castLE hle r) *
      Real.relu (⟪wPad i (Fin.castLE hle r), u⟫ + bPad i (Fin.castLE hle r)) = _
    simp [cPad, wPad, bPad]
  rw [WithLp.ofLp_sub, Pi.sub_apply, hpad_eq]
  exact hbd i u hu

/-! ### 3. Sharpness Counterexamples on Activation Hypotheses -/

/-- Non-polynomiality / nonlinearity sharpness: with identity activation `σ = id`, every
`FeedForwardNet id 1 1` of arbitrary depth and hidden widths is affine, so none can approximate
`u ↦ |u₀|` on `Metric.closedBall 0 1` within `1 / 2` in the Euclidean norm. -/
theorem not_exists_feedForwardNet_id_norm_sub_lt_abs :
    ¬ ∃ f : FeedForwardNet id 1 1,
      ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ‖WithLp.toLp 2 ![|u.ofLp 0|] - f u‖ < 1 / 2 := by
  rintro ⟨f, hf⟩
  let j₀ : Fin (f.toMLPSpec.width (Fin.last (f.hiddenDepth + 2))) :=
    Fin.cast f.toMLPSpec_width_last.symm 0
  let a : ℝ := f.toMLPSpec.weightProduct (fun k ↦ (f.params k).1)
    (Fin.last (f.hiddenDepth + 2)) j₀ (0 : Fin 1)
  let d : ℝ := f.toMLPSpec.evalPrefix f.params 0 (Fin.last (f.hiddenDepth + 2)) j₀
  refine Real.not_exists_affine_abs_lt_half ⟨a, d, fun t ht ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
  have hu0 : u.ofLp 0 = t := rfl
  have hu : u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, hu0, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
    exact abs_le.mpr ht
  have haff : (f u).ofLp 0 = a * t + d := by
    have h0 : (f u).ofLp 0 = f.toMLPSpec.realize f.params u.ofLp j₀ := by
      rw [FeedForwardNet.ofLp_eval_apply]
    have hr := congrFun (f.toMLPSpec.realize_def f.params u.ofLp) j₀
    have hid := congrFun (f.toMLPSpec.evalPrefix_eq_mulVec_add_of_activation_eq_id (fun _ ↦ rfl)
      f.params u.ofLp (Fin.last (f.hiddenDepth + 2))) j₀
    refine (h0.trans (hr.trans hid)).trans ?_
    change (∑ k : Fin 1,
      f.toMLPSpec.weightProduct (fun j ↦ (f.params j).1) (Fin.last (f.hiddenDepth + 2)) j₀ k *
        u.ofLp k) + d = a * t + d
    rw [Fin.sum_univ_one, hu0]
  have hlt := hf u hu
  rw [EuclideanSpace.norm_eq] at hlt
  simp only [Fin.sum_univ_one, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
    hu0, haff, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs] at hlt
  exact hlt

/-- Non-constancy sharpness: with any constant activation `fun _ ↦ c`, no
`FeedForwardNet (fun _ ↦ c) 1 1` of arbitrary depth and hidden widths can approximate the identity
map on `Metric.closedBall 0 1` within `1 / 2`. -/
theorem not_exists_feedForwardNet_const_norm_sub_lt (c : ℝ) :
    ¬ ∃ f : FeedForwardNet (fun _ ↦ c) 1 1,
      ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖u - f u‖ < 1 / 2 := by
  rintro ⟨f, hf⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have h0 := hf 0 (mem_closedBall_self zero_le_one)
  have h1 := hf e₀ (by rw [mem_closedBall, dist_zero_right, he₀_norm])
  rw [zero_sub, norm_neg] at h0
  rw [f.eval_const_activation c e₀] at h1
  have htri : (1 : ℝ) ≤ ‖e₀ - f 0‖ + ‖f 0‖ := by
    calc (1 : ℝ) = ‖e₀‖ := he₀_norm.symm
      _ = ‖(e₀ - f 0) + f 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖e₀ - f 0‖ + ‖f 0‖ := norm_add_le _ _
  linarith

/-! ### 4. Finite-Dimensional Hausdorff TVS Linear Homeomorphism Bridges -/

section FiniteDimensionalTVS

section SubmoduleCoords

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [Module ℝ X] [ContinuousSMul ℝ X] [T2Space X]

/-- Canonical linear homeomorphism (`≃L[ℝ]`) between a finite-dimensional subspace `E` of a
Hausdorff real topological vector space `X` and `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`. -/
def continuousLinearEquivEuclideanSpace (E : Submodule ℝ X) [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm

/-- For a finite-dimensional subspace `E` of a Hausdorff real topological vector space `X`, a
linear homeomorphism `E ≃L[ℝ] EuclideanSpace ℝ (Fin k)` exists if and only if
`Module.finrank ℝ E = k`. -/
theorem nonempty_continuousLinearEquiv_euclideanSpace_iff
    (E : Submodule ℝ X) [FiniteDimensional ℝ E] (k : ℕ) :
    Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin k)) ↔ Module.finrank ℝ E = k := by
  rw [FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq,
    finrank_euclideanSpace_fin]

end SubmoduleCoords

/-- Uniform zero-neighborhood transfer along a linear homeomorphism `φ : E ≃L[ℝ] ℝ^m` into a
subspace `E` of an arbitrary topological additive real module `Y`: for every `V ∈ 𝓝 (0 : Y)`,
there exists `ε > 0` such that `‖w₁ - w₂‖ < ε` in the Euclidean norm implies
`(φ.symm w₁ : Y) - (φ.symm w₂ : Y) ∈ V`. -/
theorem exists_pos_norm_sub_lt_mem_of_nhds_zero
    {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {E : Submodule ℝ Y} {m : ℕ} (φ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    {V : Set Y} (hV : V ∈ 𝓝 (0 : Y)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w₁ w₂ : EuclideanSpace ℝ (Fin m),
      ‖w₁ - w₂‖ < ε → (φ.symm w₁ : Y) - (φ.symm w₂ : Y) ∈ V := by
  let g : EuclideanSpace ℝ (Fin m) → Y := fun w ↦ (φ.symm w : Y)
  have hg : Continuous g := continuous_subtype_val.comp φ.symm.continuous
  have hg0 : g 0 = 0 := by simp [g]
  have hpre : g ⁻¹' V ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin m)) :=
    hg.continuousAt.preimage_mem_nhds (hg0.symm ▸ hV)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨ε, hε, fun w₁ w₂ hw ↦ ?_⟩
  have hmem : g (w₁ - w₂) ∈ V := hball (by simpa [mem_ball, dist_zero_right] using hw)
  simpa [g, map_sub] using hmem

/-- Finite-dimensional TVS approximation bridge: given linear homeomorphisms `φ₁ : E₁ ≃L[ℝ] ℝ^n`
and `φ₂ : E₂ ≃L[ℝ] ℝ^m`, a compact set `K₁ ⊆ E₁`, a continuous map `G : K₁ → E₂`, and a zero
neighborhood `V ∈ 𝓝 (0 : Y)` in any topological additive real module `Y`, there exists a two-layer
feed-forward network `f : FeedForwardNet σ n m` (`f.hiddenDepth = 0`) for any continuous bounded
non-constant activation `σ` such that `(G z : Y) - (φ₂.symm (f (φ₁ z.1)) : Y) ∈ V` for all
`z : K₁`. -/
theorem exists_feedForwardNet_sub_symm_mem_of_isCompact {X Y : Type*}
    [AddCommGroup X] [TopologicalSpace X] [Module ℝ X]
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {E₁ : Submodule ℝ X} {E₂ : Submodule ℝ Y} {n m : ℕ}
    (φ₁ : E₁ ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ₂ : E₂ ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    {K₁ : Set E₁} (hK₁ : IsCompact K₁) {G : K₁ → E₂} (hG : Continuous G)
    {V : Set Y} (hV : V ∈ 𝓝 (0 : Y))
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ∃ f : FeedForwardNet σ n m, f.hiddenDepth = 0 ∧
      ∀ z : K₁, (G z : Y) - (φ₂.symm (f (φ₁ z.1)) : Y) ∈ V := by
  let C : Set (EuclideanSpace ℝ (Fin n)) := φ₁ '' K₁
  have hC : IsCompact C := hK₁.image φ₁.continuous
  have hback : ∀ u : C, φ₁.symm u.1 ∈ K₁ := by
    rintro ⟨u, z, hz, rfl⟩
    simpa using hz
  let F : C → EuclideanSpace ℝ (Fin m) := fun u ↦ φ₂ (G ⟨φ₁.symm u.1, hback u⟩)
  have hF : Continuous F :=
    φ₂.continuous.comp
      (hG.comp ((φ₁.symm.continuous.comp continuous_subtype_val).codRestrict hback))
  obtain ⟨ε, hε, hVε⟩ := exists_pos_norm_sub_lt_mem_of_nhds_zero φ₂ hV
  obtain ⟨f, hdepth, hf⟩ :=
    exists_twoLayer_feedForwardNet_subtype_norm_sub_lt hσ hbdd hnc hC hF hε
  refine ⟨f, hdepth, fun z ↦ ?_⟩
  let u : C := ⟨φ₁ z.1, ⟨z.1, z.2, rfl⟩⟩
  have hz_eq : (⟨φ₁.symm u.1, hback u⟩ : K₁) = z := Subtype.ext (φ₁.symm_apply_apply z.1)
  have hFu : F u = φ₂ (G z) := by simp [F, hz_eq]
  have hnorm : ‖φ₂ (G z) - f (φ₁ z.1)‖ < ε := hFu ▸ hf u
  have hmem := hVε (φ₂ (G z)) (f (φ₁ z.1)) hnorm
  rwa [φ₂.symm_apply_apply] at hmem

/-- `Real.tanh` specialization of `exists_feedForwardNet_sub_symm_mem_of_isCompact` with zero
activation hypotheses. -/
theorem exists_feedForwardNet_tanh_sub_symm_mem_of_isCompact {X Y : Type*}
    [AddCommGroup X] [TopologicalSpace X] [Module ℝ X]
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {E₁ : Submodule ℝ X} {E₂ : Submodule ℝ Y} {n m : ℕ}
    (φ₁ : E₁ ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ₂ : E₂ ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    {K₁ : Set E₁} (hK₁ : IsCompact K₁) {G : K₁ → E₂} (hG : Continuous G)
    {V : Set Y} (hV : V ∈ 𝓝 (0 : Y)) :
    ∃ f : FeedForwardNet Real.tanh n m, f.hiddenDepth = 0 ∧
      ∀ z : K₁, (G z : Y) - (φ₂.symm (f (φ₁ z.1)) : Y) ∈ V :=
  exists_feedForwardNet_sub_symm_mem_of_isCompact φ₁ φ₂ hK₁ hG hV
    ShallowNetwork.contDiff_tanh.continuous ⟨1, ShallowNetwork.abs_tanh_le_one⟩
    ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩

/-- `Real.relu` specialization of the finite-dimensional TVS approximation bridge with zero
activation hypotheses. -/
theorem exists_feedForwardNet_relu_sub_symm_mem_of_isCompact {X Y : Type*}
    [AddCommGroup X] [TopologicalSpace X] [Module ℝ X]
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {E₁ : Submodule ℝ X} {E₂ : Submodule ℝ Y} {n m : ℕ}
    (φ₁ : E₁ ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ₂ : E₂ ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    {K₁ : Set E₁} (hK₁ : IsCompact K₁) {G : K₁ → E₂} (hG : Continuous G)
    {V : Set Y} (hV : V ∈ 𝓝 (0 : Y)) :
    ∃ f : FeedForwardNet Real.relu n m,
      ∀ z : K₁, (G z : Y) - (φ₂.symm (f (φ₁ z.1)) : Y) ∈ V := by
  let C : Set (EuclideanSpace ℝ (Fin n)) := φ₁ '' K₁
  have hC : IsCompact C := hK₁.image φ₁.continuous
  have hback : ∀ u : C, φ₁.symm u.1 ∈ K₁ := by
    rintro ⟨u, z, hz, rfl⟩
    simpa using hz
  let F₀ : C → EuclideanSpace ℝ (Fin m) := fun u ↦ φ₂ (G ⟨φ₁.symm u.1, hback u⟩)
  have hF₀ : Continuous F₀ :=
    φ₂.continuous.comp
      (hG.comp ((φ₁.symm.continuous.comp continuous_subtype_val).codRestrict hback))
  have hcoord : ∀ i : Fin m, ∃ gi : C(EuclideanSpace ℝ (Fin n), ℝ),
      ∀ u : C, gi u.1 = (F₀ u).ofLp i := fun i ↦ by
    let fi : C(C, ℝ) := ⟨fun u : C ↦ (F₀ u).ofLp i,
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp hF₀⟩
    obtain ⟨gi, hgi⟩ := fi.exists_restrict_eq hC.isClosed
    exact ⟨gi, fun u ↦ congr($hgi u)⟩
  choose gi hgi using hcoord
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun u ↦ WithLp.toLp 2 fun i ↦ gi i u
  have hF : Continuous F :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (gi i).continuous)
  obtain ⟨ε, hε, hVε⟩ := exists_pos_norm_sub_lt_mem_of_nhds_zero φ₂ hV
  obtain ⟨f, hf⟩ := exists_feedForwardNet_relu_norm_sub_lt hC hF.continuousOn hε
  refine ⟨f, fun z ↦ ?_⟩
  let u : C := ⟨φ₁ z.1, ⟨z.1, z.2, rfl⟩⟩
  have hz_eq : (⟨φ₁.symm u.1, hback u⟩ : K₁) = z := Subtype.ext (φ₁.symm_apply_apply z.1)
  have hFu : F u.1 = φ₂ (G z) := by
    ext i
    simp [F, hgi i u, F₀, hz_eq]
  have hnorm : ‖φ₂ (G z) - f (φ₁ z.1)‖ < ε := hFu ▸ hf u.1 u.2
  have hmem := hVε (φ₂ (G z)) (f (φ₁ z.1)) hnorm
  rwa [φ₂.symm_apply_apply] at hmem

end FiniteDimensionalTVS

end Papers.arxiv_2609_07942
