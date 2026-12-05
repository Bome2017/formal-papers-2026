module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Deep belief networks are
   exact", arXiv:2609.05572 (v1), https://arxiv.org/abs/2609.05572. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Core Definitions for Sigmoid Belief Networks and Probability Sharing

This module defines the fundamental objects used to formalize Gleb Smirnov's paper
*Deep belief networks are exact* (`arXiv:2609.05572v1`):

- Binary spin configurations `Fin d → Bool` identified with `{-1, 1}^d` via
  `ProbabilityTheory.spinVal`, inner products `spinDot`, and an enumeration
  `enumConfig : Fin (2 ^ n) ≃ (Fin n → Bool)`.
- Sigmoid belief networks (`SigmoidBeliefNetwork n`) with finite weight matrices and bias vectors,
  layer depth `depth = numSteps + 1`, maximal layer width `maxWidth`, product Bernoulli layer
  transitions `bernoulliVec`, recursive layer distributions `layerDistFromTop`, and visible-layer
  distribution `visibleDist`.
- Sutskever–Hinton probability sharing `shareStep` / `shareKernel`, iterated sharing map
  `iteratedSharing`, explicit inverse `invSharing`, and open unit hypercube `openCube`.

## Main declarations

- `Papers.arxiv_2609_05572.SigmoidBeliefNetwork`: finite-parameter sigmoid belief network with
  visible dimension `n`.
- `Papers.arxiv_2609_05572.SigmoidBeliefNetwork.visibleDist`: probability mass function of the
  visible layer $V_0$.
- `Papers.arxiv_2609_05572.shareStep`, `Papers.arxiv_2609_05572.shareKernel`: single
  probability-sharing transition from $x_0$ to $x_i$ with parameter $p$.
- `Papers.arxiv_2609_05572.iteratedSharing`, `Papers.arxiv_2609_05572.invSharing`: the
  bijection $\Phi : (0, 1)^M \to \Delta^\circ$ and its explicit inverse $\Phi^{-1}$.
- `Papers.arxiv_2609_05572.openCube`: the open unit hypercube $(0, 1)^m \subseteq \mathbb{R}^m$.

## Source correspondence

Source file: `main.tex` (`arXiv:2609.05572v1`):
- Section 1 (, lines 110–145): `SigmoidBeliefNetwork`, `bernoulliVec`,
  `SigmoidBeliefNetwork.stepKernel`, `SigmoidBeliefNetwork.layerDistFromTop`,
  `SigmoidBeliefNetwork.visibleDist`.
- Section 2 (, lines 201–248, 459–468): `enumConfig`, `xZero`,
  `xTarget`, `shareStep`, `shareKernel`, `iteratedSharing`.
- Section 3 (, lines 515–536): `openCube`, `invSharing`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_05572

/-! ### Binary configurations and spin vectors -/

section BinaryConfigs

/-- Real spin vector in $\{-1, 1\}^d \subseteq \mathbb{R}^d$ associated to `v : Fin d → Bool`. -/
def spinVec {d : ℕ} (v : Fin d → Bool) : Fin d → ℝ :=
  fun j ↦ ProbabilityTheory.spinVal (v j)

/-- Unfolding formula for `spinVec`. -/
lemma spinVec_def {d : ℕ} (v : Fin d → Bool) :
    spinVec v = fun j ↦ ProbabilityTheory.spinVal (v j) :=
  rfl

/-- Coordinate evaluation of `spinVec`. -/
@[simp]
lemma spinVec_apply {d : ℕ} (v : Fin d → Bool) (j : Fin d) :
    spinVec v j = ProbabilityTheory.spinVal (v j) :=
  rfl

/-- Euclidean inner product $\langle x, y \rangle = \sum_{j} x_j y_j$ of two binary spin
configurations in $\{-1, 1\}^d$. -/
def spinDot {d : ℕ} (x y : Fin d → Bool) : ℝ :=
  ∑ j : Fin d, spinVec x j * spinVec y j

/-- Unfolding formula for `spinDot`. -/
lemma spinDot_def {d : ℕ} (x y : Fin d → Bool) :
    spinDot x y = ∑ j : Fin d, spinVec x j * spinVec y j :=
  rfl

/-- Enumeration `Fin (2 ^ n) ≃ (Fin n → Bool)` ordering the $2^n$ binary configurations as
$\{x_0, x_1, \dots, x_M\}$ with $M = 2^n - 1$. -/
noncomputable def enumConfig (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Bool) = 2 ^ n)).symm

/-- Base configuration $x_0 \in \{-1, 1\}^n$ (index $0$ of `enumConfig n`). -/
noncomputable def xZero (n : ℕ) : Fin n → Bool :=
  enumConfig n ⟨0, Nat.two_pow_pos n⟩

/-- Target configuration $x_{i+1} \in \{-1, 1\}^n$ for $i \in \mathrm{Fin}(2^n - 1)$. -/
noncomputable def xTarget (n : ℕ) (i : Fin (2 ^ n - 1)) : Fin n → Bool :=
  enumConfig n ⟨i.1 + 1, by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega⟩

end BinaryConfigs

/-! ### Sigmoid belief networks -/

section SigmoidBeliefNetwork

/-- Bernoulli probability mass function on `Bool` with $\mathbb{P}(\mathrm{true}) = p$ and
$\mathbb{P}(\mathrm{false}) = 1 - p$. -/
noncomputable def bernoulliBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  (ProbabilityTheory.isProbDist_binaryPrior hp0 hp1).toPMF.map (fun ω : Fin 2 ↦ ω = 0)

/-- Probability of `true` under `bernoulliBool`. -/
@[simp]
lemma bernoulliBool_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliBool p hp0 hp1 true = ENNReal.ofReal p := by
  simp [bernoulliBool, PMF.map_apply]

/-- Probability of `false` under `bernoulliBool`. -/
@[simp]
lemma bernoulliBool_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliBool p hp0 hp1 false = ENNReal.ofReal (1 - p) := by
  simp [bernoulliBool, PMF.map_apply, Fin.sum_univ_two]

/-- Real Bernoulli factor `Real.sigmoid u` when `b = true` and `1 - Real.sigmoid u` when
`b = false`. -/
noncomputable def bernoulliFactor (u : ℝ) (b : Bool) : ℝ :=
  if b then Real.sigmoid u else 1 - Real.sigmoid u

/-- Unfolding formula for `bernoulliFactor`. -/
lemma bernoulliFactor_def (u : ℝ) (b : Bool) :
    bernoulliFactor u b = if b then Real.sigmoid u else 1 - Real.sigmoid u :=
  rfl

/-- Evaluation of `bernoulliFactor` at `true`. -/
@[simp]
lemma bernoulliFactor_true (u : ℝ) : bernoulliFactor u true = Real.sigmoid u :=
  rfl

/-- Evaluation of `bernoulliFactor` at `false`. -/
@[simp]
lemma bernoulliFactor_false (u : ℝ) : bernoulliFactor u false = 1 - Real.sigmoid u :=
  rfl

/-- Product weight of a binary vector `v : Fin m → Bool` under independent logistic logits `u`. -/
noncomputable def bernoulliVecWeight {m : ℕ} (u : Fin m → ℝ) (v : Fin m → Bool) : ℝ :=
  ∏ j : Fin m, bernoulliFactor (u j) (v j)

/-- Unfolding formula for `bernoulliVecWeight`. -/
lemma bernoulliVecWeight_def {m : ℕ} (u : Fin m → ℝ) (v : Fin m → Bool) :
    bernoulliVecWeight u v = ∏ j : Fin m, bernoulliFactor (u j) (v j) :=
  rfl

/-- Product Bernoulli probability mass function on `Fin m → Bool` with independent coordinates
$\mathbb{P}(V(j) = 1) = \sigma(u(j))$. -/
noncomputable def bernoulliVec {m : ℕ} (u : Fin m → ℝ) : PMF (Fin m → Bool) :=
  PMF.ofFintype (fun v ↦ ENNReal.ofReal (bernoulliVecWeight u v)) <| by
    have hnn : ∀ v : Fin m → Bool, 0 ≤ bernoulliVecWeight u v := fun v ↦
      Finset.prod_nonneg fun j _ ↦ by
        cases v j <;> simp [bernoulliFactor, Real.sigmoid_nonneg, Real.sigmoid_le_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hnn v]
    have hsum : ∑ v : Fin m → Bool, bernoulliVecWeight u v = 1 := by
      simp only [bernoulliVecWeight_def]
      rw [← Fintype.prod_sum]
      simp [bernoulliFactor]
    rw [hsum, ENNReal.ofReal_one]

/-- Pointwise mass formula for `bernoulliVec`. -/
@[simp]
lemma bernoulliVec_apply {m : ℕ} (u : Fin m → ℝ) (v : Fin m → Bool) :
    bernoulliVec u v = ENNReal.ofReal (bernoulliVecWeight u v) :=
  PMF.ofFintype_apply _ v

/-- Real-valued probability mass of `bernoulliVec`. -/
lemma toReal_bernoulliVec_apply {m : ℕ} (u : Fin m → ℝ) (v : Fin m → Bool) :
    (bernoulliVec u v).toReal = bernoulliVecWeight u v := by
  rw [bernoulliVec_apply, ENNReal.toReal_ofReal]
  exact Finset.prod_nonneg fun j _ ↦ by
    cases v j <;> simp [bernoulliFactor, Real.sigmoid_nonneg, Real.sigmoid_le_one]

/-- A sigmoid belief network with visible layer dimension $n$ and $N$ downward transitions
between layers $V_N, \dots, V_0$ of dimensions $d_N, \dots, d_0 = n$. -/
structure SigmoidBeliefNetwork (n : ℕ) where
  /-- Number $N$ of downward layer transitions (so the network has $N + 1$ layers). -/
  numSteps : ℕ
  /-- Layer dimensions $d_0, d_1, \dots, d_N$. -/
  dims : Fin (numSteps + 1) → ℕ
  /-- Visible layer dimension $d_0 = n$. -/
  dims_zero : dims 0 = n
  /-- Top-layer bias vector $b_N \in \mathbb{R}^{d_N}$. -/
  topBias : Fin (dims (Fin.last numSteps)) → ℝ
  /-- Downward weight matrices $W_k \in \mathbb{R}^{d_k \times d_{k+1}}$ for $k = 0, \dots, N-1$. -/
  weights : (k : Fin numSteps) → Matrix (Fin (dims k.castSucc)) (Fin (dims k.succ)) ℝ
  /-- Downward bias vectors $b_k \in \mathbb{R}^{d_k}$ for $k = 0, \dots, N-1$. -/
  biases : (k : Fin numSteps) → Fin (dims k.castSucc) → ℝ

namespace SigmoidBeliefNetwork

/-- Total number of layers $N + 1$ of a sigmoid belief network (its depth in the sense of
Sutskever–Hinton). -/
def depth {n : ℕ} (net : SigmoidBeliefNetwork n) : ℕ :=
  net.numSteps + 1

/-- Unfolding formula for `SigmoidBeliefNetwork.depth`. -/
lemma depth_def {n : ℕ} (net : SigmoidBeliefNetwork n) :
    net.depth = net.numSteps + 1 :=
  rfl

/-- Maximal layer width $\max_{0 \le k \le N} d_k$ of a sigmoid belief network. -/
def maxWidth {n : ℕ} (net : SigmoidBeliefNetwork n) : ℕ :=
  Finset.univ.sup net.dims

/-- Unfolding formula for `SigmoidBeliefNetwork.maxWidth`. -/
lemma maxWidth_def {n : ℕ} (net : SigmoidBeliefNetwork n) :
    net.maxWidth = Finset.univ.sup net.dims :=
  rfl

/-- Pre-activation vector $U_k(v) = W_k v + b_k \in \mathbb{R}^{d_k}$ given upper-layer
configuration `v : Fin (dims k.succ) → Bool`. -/
def preActivation {n : ℕ} (net : SigmoidBeliefNetwork n) (k : Fin net.numSteps)
    (v : Fin (net.dims k.succ) → Bool) : Fin (net.dims k.castSucc) → ℝ :=
  (net.weights k).mulVec (spinVec v) + net.biases k

/-- Unfolding formula for `SigmoidBeliefNetwork.preActivation`. -/
lemma preActivation_def {n : ℕ} (net : SigmoidBeliefNetwork n) (k : Fin net.numSteps)
    (v : Fin (net.dims k.succ) → Bool) :
    net.preActivation k v = (net.weights k).mulVec (spinVec v) + net.biases k :=
  rfl

/-- Coordinate evaluation of `SigmoidBeliefNetwork.preActivation`. -/
@[simp]
lemma preActivation_apply {n : ℕ} (net : SigmoidBeliefNetwork n) (k : Fin net.numSteps)
    (v : Fin (net.dims k.succ) → Bool) (r : Fin (net.dims k.castSucc)) :
    net.preActivation k v r = (net.weights k).mulVec (spinVec v) r + net.biases k r :=
  rfl

/-- One-step downward Markov kernel from layer $k + 1$ to layer $k$. -/
noncomputable def stepKernel {n : ℕ} (net : SigmoidBeliefNetwork n) (k : Fin net.numSteps)
    (v : Fin (net.dims k.succ) → Bool) : PMF (Fin (net.dims k.castSucc) → Bool) :=
  bernoulliVec (net.preActivation k v)

/-- Unfolding formula for `SigmoidBeliefNetwork.stepKernel`. -/
lemma stepKernel_def {n : ℕ} (net : SigmoidBeliefNetwork n) (k : Fin net.numSteps)
    (v : Fin (net.dims k.succ) → Bool) :
    net.stepKernel k v = bernoulliVec (net.preActivation k v) :=
  rfl

/-- Layer index `N - m` after `m` downward generation steps from the top layer `N`. -/
def layerIdxFromTop {n : ℕ} (net : SigmoidBeliefNetwork n) (m : ℕ) (hm : m ≤ net.numSteps) :
    Fin (net.numSteps + 1) :=
  ⟨net.numSteps - m, by omega⟩

/-- Unfolding formula for `SigmoidBeliefNetwork.layerIdxFromTop`. -/
lemma layerIdxFromTop_def {n : ℕ} (net : SigmoidBeliefNetwork n) (m : ℕ) (hm : m ≤ net.numSteps) :
    net.layerIdxFromTop m hm = ⟨net.numSteps - m, by omega⟩ :=
  rfl

/-- Probability distribution of the layer reached after `m` downward transitions from the top
layer $V_N$. -/
noncomputable def layerDistFromTop {n : ℕ} (net : SigmoidBeliefNetwork n) :
    (m : ℕ) → (hm : m ≤ net.numSteps) → PMF (Fin (net.dims (net.layerIdxFromTop m hm)) → Bool)
  | 0, _ =>
    have hidx : net.layerIdxFromTop 0 (Nat.zero_le _) = Fin.last net.numSteps :=
      Fin.ext (Nat.sub_zero net.numSteps)
    (bernoulliVec net.topBias).map (fun v j ↦ v (Fin.cast (congrArg net.dims hidx) j))
  | m + 1, hm =>
    let k : Fin net.numSteps := ⟨net.numSteps - (m + 1), by omega⟩
    have hsucc : k.succ = net.layerIdxFromTop m (Nat.le_of_succ_le hm) :=
      Fin.ext (by dsimp [k, layerIdxFromTop]; omega)
    have hcast : k.castSucc = net.layerIdxFromTop (m + 1) hm :=
      Fin.ext (by dsimp [k, layerIdxFromTop])
    ((net.layerDistFromTop m (Nat.le_of_succ_le hm)).bind
      (fun v ↦ net.stepKernel k (fun j ↦ v (Fin.cast (congrArg net.dims hsucc) j)))).map
      (fun v j ↦ v (Fin.cast (congrArg net.dims hcast.symm) j))

/-- Base case `m = 0` of `SigmoidBeliefNetwork.layerDistFromTop`. -/
lemma layerDistFromTop_zero {n : ℕ} (net : SigmoidBeliefNetwork n) (hm : 0 ≤ net.numSteps) :
    net.layerDistFromTop 0 hm =
      (bernoulliVec net.topBias).map
        (fun v j ↦ v (Fin.cast (congrArg net.dims (Fin.ext (Nat.sub_zero net.numSteps))) j)) :=
  rfl

/-- Recursive step `m + 1` of `SigmoidBeliefNetwork.layerDistFromTop`. -/
lemma layerDistFromTop_succ {n : ℕ} (net : SigmoidBeliefNetwork n) (m : ℕ)
    (hm : m + 1 ≤ net.numSteps) :
    net.layerDistFromTop (m + 1) hm =
      let k : Fin net.numSteps := ⟨net.numSteps - (m + 1), by omega⟩
      have hsucc : k.succ = net.layerIdxFromTop m (Nat.le_of_succ_le hm) :=
        Fin.ext (by dsimp [k, layerIdxFromTop]; omega)
      have hcast : k.castSucc = net.layerIdxFromTop (m + 1) hm :=
        Fin.ext (by dsimp [k, layerIdxFromTop])
      ((net.layerDistFromTop m (Nat.le_of_succ_le hm)).bind
        (fun v ↦ net.stepKernel k (fun j ↦ v (Fin.cast (congrArg net.dims hsucc) j)))).map
        (fun v j ↦ v (Fin.cast (congrArg net.dims hcast.symm) j)) :=
  rfl

/-- Visible-layer distribution (law of $V_0$) represented by the sigmoid belief network. -/
noncomputable def visibleDist {n : ℕ} (net : SigmoidBeliefNetwork n) : PMF (Fin n → Bool) :=
  have hzero : net.layerIdxFromTop net.numSteps (le_refl _) = 0 :=
    Fin.ext (Nat.sub_self net.numSteps)
  (net.layerDistFromTop net.numSteps (le_refl _)).map
    (fun v j ↦ v (Fin.cast (net.dims_zero.symm.trans (congrArg net.dims hzero.symm)) j))

/-- Unfolding formula for `SigmoidBeliefNetwork.visibleDist`. -/
lemma visibleDist_def {n : ℕ} (net : SigmoidBeliefNetwork n) :
    net.visibleDist =
      have hzero : net.layerIdxFromTop net.numSteps (le_refl _) = 0 :=
        Fin.ext (Nat.sub_self net.numSteps)
      (net.layerDistFromTop net.numSteps (le_refl _)).map
        (fun v j ↦ v (Fin.cast (net.dims_zero.symm.trans (congrArg net.dims hzero.symm)) j)) :=
  rfl

end SigmoidBeliefNetwork

end SigmoidBeliefNetwork

/-! ### Probability sharing and simplex coordinates -/

section SharingAndSimplex

/-- Single Sutskever–Hinton probability-sharing linear operator transferring a fraction `p` of
mass from `x₀` to `xᵢ`. -/
def shareStep {n : ℕ} (x₀ xᵢ : Fin n → Bool) (p : ℝ)
    (μ : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  if x = x₀ then (1 - p) * μ x₀
  else if x = xᵢ then μ xᵢ + p * μ x₀
  else μ x

/-- Unfolding formula for `shareStep`. -/
lemma shareStep_def {n : ℕ} (x₀ xᵢ : Fin n → Bool) (p : ℝ)
    (μ : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    shareStep x₀ xᵢ p μ x =
      if x = x₀ then (1 - p) * μ x₀
      else if x = xᵢ then μ xᵢ + p * μ x₀
      else μ x :=
  rfl

/-- Evaluation of `shareStep` at `x₀`. -/
@[simp]
lemma shareStep_apply_left {n : ℕ} (x₀ xᵢ : Fin n → Bool) (p : ℝ) (μ : (Fin n → Bool) → ℝ) :
    shareStep x₀ xᵢ p μ x₀ = (1 - p) * μ x₀ := by
  simp [shareStep]

/-- Evaluation of `shareStep` at `xᵢ` when `x₀ ≠ xᵢ`. -/
@[simp]
lemma shareStep_apply_right {n : ℕ} {x₀ xᵢ : Fin n → Bool} (hne : x₀ ≠ xᵢ) (p : ℝ)
    (μ : (Fin n → Bool) → ℝ) :
    shareStep x₀ xᵢ p μ xᵢ = μ xᵢ + p * μ x₀ := by
  simp [shareStep, Ne.symm hne]

/-- Evaluation of `shareStep` at `x` distinct from `x₀` and `xᵢ`. -/
lemma shareStep_apply_of_ne {n : ℕ} {x₀ xᵢ x : Fin n → Bool} (hx₀ : x ≠ x₀) (hxᵢ : x ≠ xᵢ)
    (p : ℝ) (μ : (Fin n → Bool) → ℝ) :
    shareStep x₀ xᵢ p μ x = μ x := by
  simp [shareStep, hx₀, hxᵢ]

/-- Markov kernel on `Fin n → Bool` realizing a single sharing from `x₀` to `xᵢ` with parameter
`p ∈ [0, 1]`. -/
noncomputable def shareKernel {n : ℕ} (x₀ xᵢ : Fin n → Bool) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Bool) : PMF (Fin n → Bool) :=
  if x = x₀ then
    (bernoulliBool p hp0 hp1).map (fun b ↦ if b then xᵢ else x₀)
  else
    PMF.pure x

/-- Unfolding formula for `shareKernel`. -/
lemma shareKernel_def {n : ℕ} (x₀ xᵢ : Fin n → Bool) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Bool) :
    shareKernel x₀ xᵢ p hp0 hp1 x =
      if x = x₀ then
        (bernoulliBool p hp0 hp1).map (fun b ↦ if b then xᵢ else x₀)
      else
        PMF.pure x :=
  rfl

/-- Iterated sharing map $\Phi : \mathbb{R}^M \to (\{-1, 1\}^n \to \mathbb{R})$ starting from
the Dirac mass at $x_0$ and sequentially sharing from $x_0$ to $x_{i+1}$ with parameter $p_i$. -/
noncomputable def iteratedSharing (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) : (Fin n → Bool) → ℝ :=
  Fin.foldl (2 ^ n - 1) (fun μ i ↦ shareStep (xZero n) (xTarget n i) (p i) μ)
    (Pi.single (xZero n) 1)

/-- Explicit inverse $\Phi^{-1}$ sending a strictly positive distribution $\pi$ on $\{-1, 1\}^n$
to its sharing parameters $p_i = \pi(x_{i+1}) / (\pi(x_0) + \sum_{m \ge i} \pi(x_{m+1}))$. -/
noncomputable def invSharing (n : ℕ) (π : (Fin n → Bool) → ℝ) (i : Fin (2 ^ n - 1)) : ℝ :=
  π (xTarget n i) /
    (π (xZero n) + ∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ i ≤ m), π (xTarget n m))

/-- Unfolding formula for `invSharing`. -/
lemma invSharing_def (n : ℕ) (π : (Fin n → Bool) → ℝ) (i : Fin (2 ^ n - 1)) :
    invSharing n π i =
      π (xTarget n i) /
        (π (xZero n) +
          ∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ i ≤ m), π (xTarget n m)) :=
  rfl

/-- Open unit hypercube $(0, 1)^m \subseteq \mathbb{R}^m$. -/
def openCube (m : ℕ) : Set (Fin m → ℝ) :=
  {p | ∀ i : Fin m, 0 < p i ∧ p i < 1}

/-- Unfolding formula for `openCube`. -/
lemma openCube_def (m : ℕ) :
    openCube m = {p : Fin m → ℝ | ∀ i : Fin m, 0 < p i ∧ p i < 1} :=
  rfl

/-- Membership characterization for `openCube`. -/
@[simp, grind =]
lemma mem_openCube_iff {m : ℕ} {p : Fin m → ℝ} :
    p ∈ openCube m ↔ ∀ i : Fin m, 0 < p i ∧ p i < 1 :=
  Iff.rfl

end SharingAndSimplex

end Papers.arxiv_2609_05572
