module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.Model
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef

/-!
# Multinomial Shuffled-Histogram Model and Fisher Information

This module formalizes the multinomial shuffled-histogram estimation model and simplex Fisher
information geometry of Alex
Shvets, *"Growing Alphabets in Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation
Bounds, and Low-Budget Equivariant Design"* (`arXiv:2603.18080v2`):

1. **Shuffled-histogram observation model**: marginal output distribution `marginalOutputDist`,
   i.i.d. tuple and shuffled-histogram laws `iidTupleDist` and `iidHistDist`, expectation
   transfer `sum_iidHistDist_mul`, and squared $\ell^2$ estimation risk `histRisk`.
2. **Simplex tangent space and Fisher information**: tangent subspace `tangentSubspace`,
   orthogonal projection `tangentProj`, Fisher information matrix `channelFisherMatrix`, exact
   bilinear and quadratic forms `dotProduct_mulVec_channelFisherMatrix` and
   `dotProduct_mulVec_channelFisherMatrix_self`, positive semidefiniteness
   `posSemidef_channelFisherMatrix`, and local unbiasedness `LocallyUnbiasedAt`.

## Main declarations

- `Papers.arxiv_2603_18080.marginalOutputDist`, `Papers.arxiv_2603_18080.iidTupleDist`,
  `Papers.arxiv_2603_18080.iidHistDist`, `Papers.arxiv_2603_18080.histRisk`
- `Papers.arxiv_2603_18080.tangentSubspace`, `Papers.arxiv_2603_18080.tangentProj`,
  `Papers.arxiv_2603_18080.channelFisherMatrix`, `Papers.arxiv_2603_18080.LocallyUnbiasedAt`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`):
  `\label{eq:fisher-general}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2603_18080

/-! ### Multinomial Shuffled-Histogram Model -/

section MultinomialModel

variable {X Y : Type*}

/-- Marginal output distribution $q_\theta(y) = \sum_{x \in X} \theta_x W(y \mid x)$ induced by
prior $\theta : X \to \mathbb{R}$ and channel $W : X \to Y \to \mathbb{R}$. -/
def marginalOutputDist [Fintype X] (W : X → Y → ℝ) (θ : X → ℝ) (y : Y) : ℝ :=
  ∑ x : X, θ x * W x y

/-- Unfolding formula for `marginalOutputDist`. -/
lemma marginalOutputDist_def [Fintype X] (W : X → Y → ℝ) (θ : X → ℝ) :
    marginalOutputDist W θ = fun y ↦ ∑ x : X, θ x * W x y := rfl

/-- Pointwise evaluation of `marginalOutputDist`. -/
@[simp, grind =] lemma marginalOutputDist_apply [Fintype X] (W : X → Y → ℝ) (θ : X → ℝ)
    (y : Y) : marginalOutputDist W θ y = ∑ x : X, θ x * W x y := rfl

/-- Marginal output sum equals $\sum_{x \in X} \theta_x$ when $W$ is a discrete Markov
kernel. -/
lemma sum_marginalOutputDist [Fintype X] [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (θ : X → ℝ) :
    ∑ y : Y, marginalOutputDist W θ y = ∑ x : X, θ x := by
  simp only [marginalOutputDist_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, hW.sum_eq_one x, mul_one]

/-- When $W$ is a discrete Markov kernel and $\theta \in \Delta_X$, `marginalOutputDist W θ` is a
probability distribution on $Y$. -/
theorem isProbDist_marginalOutputDist [Fintype X] [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {θ : X → ℝ} (hθ : θ ∈ SimplexSet) :
    IsProbDist (marginalOutputDist W θ) := by
  rw [mem_simplexSet_iff, isProbDist_iff] at hθ; rw [isProbDist_iff]
  exact ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hθ.1 x) (hW.nonneg x y),
    by rw [sum_marginalOutputDist hW θ, hθ.2]⟩

/-- Under full support of $W$ and $\theta \in \Delta_X$, every output symbol $y \in Y$ has
strictly positive marginal probability. -/
lemma marginalOutputDist_pos [Fintype X] {W : X → Y → ℝ} (hpos : HasFullSupport W)
    {θ : X → ℝ} (hθ : θ ∈ SimplexSet) (y : Y) : 0 < marginalOutputDist W θ y := by
  rw [mem_simplexSet_iff] at hθ; obtain ⟨x₀, hx₀⟩ := hθ.exists_pos; rw [marginalOutputDist_apply]
  exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hθ.nonneg x) (hpos x y).le)
    ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (hpos x₀ y)⟩

/-- Linear expansion of `marginalOutputDist W (θ + t • v) y`. -/
lemma marginalOutputDist_add_smul [Fintype X] (W : X → Y → ℝ) (θ v : X → ℝ) (t : ℝ) (y : Y) :
    marginalOutputDist W (θ + t • v) y =
      marginalOutputDist W θ y + t * ∑ x : X, v x * W x y := by
  simp only [marginalOutputDist_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

/-- Derivative of $t \mapsto q_{\theta_0 + t v}(y)$ at $t = 0$. -/
lemma hasDerivAt_marginalOutputDist [Fintype X] (W : X → Y → ℝ) (θ₀ v : X → ℝ) (y : Y) :
    HasDerivAt (fun t : ℝ ↦ marginalOutputDist W (θ₀ + t • v) y)
      (∑ x : X, v x * W x y) 0 := by
  rw [show (fun t : ℝ ↦ marginalOutputDist W (θ₀ + t • v) y) =
      fun t : ℝ ↦ marginalOutputDist W θ₀ y + t * ∑ x : X, v x * W x y from
    funext fun t ↦ marginalOutputDist_add_smul W θ₀ v t y]
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (∑ x : X, v x * W x y)).const_add
    (marginalOutputDist W θ₀ y)

/-- Induced i.i.d. $n$-tuple output distribution $q_\theta^{\otimes n}(y)$. -/
def iidTupleDist [Fintype X] (W : X → Y → ℝ) (θ : X → ℝ) (n : ℕ) (y : Fin n → Y) : ℝ :=
  ∏ i : Fin n, marginalOutputDist W θ (y i)

/-- Unfolding formula for `iidTupleDist`. -/
lemma iidTupleDist_def [Fintype X] (W : X → Y → ℝ) (θ : X → ℝ) (n : ℕ) :
    iidTupleDist W θ n = fun y ↦ ∏ i : Fin n, marginalOutputDist W θ (y i) := rfl

/-- Pointwise evaluation of `iidTupleDist`. -/
@[simp, grind =] lemma iidTupleDist_apply [Fintype X] (W : X → Y → ℝ) (θ : X → ℝ) (n : ℕ)
    (y : Fin n → Y) : iidTupleDist W θ n y = ∏ i : Fin n, marginalOutputDist W θ (y i) := rfl

/-- Under a discrete Markov kernel and $\theta \in \Delta_X$, `iidTupleDist W θ n` is a
probability distribution. -/
theorem isProbDist_iidTupleDist [Fintype X] [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {θ : X → ℝ} (hθ : θ ∈ SimplexSet) (n : ℕ) :
    IsProbDist (iidTupleDist W θ n) := by
  have hq := isProbDist_marginalOutputDist hW hθ; rw [isProbDist_iff]
  refine ⟨fun y ↦ Finset.prod_nonneg fun i _ ↦ hq.nonneg (y i), ?_⟩
  simp only [iidTupleDist_apply, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ ↦ hq.sum_eq_one

/-- Induced shuffled-histogram law $H_\theta$ on `ValidHist n` pushforwarded along
`tupleToHist`. -/
def iidHistDist [Fintype X] [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) (θ : X → ℝ) (n : ℕ)
    (N : ValidHist (Y := Y) n) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N), iidTupleDist W θ n y

/-- Unfolding formula for `iidHistDist`. -/
lemma iidHistDist_def [Fintype X] [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) (θ : X → ℝ)
    (n : ℕ) : iidHistDist W θ n = fun N ↦
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N),
        iidTupleDist W θ n y := rfl

/-- Pointwise evaluation of `iidHistDist`. -/
@[simp, grind =] lemma iidHistDist_apply [Fintype X] [Fintype Y] [DecidableEq Y]
    (W : X → Y → ℝ) (θ : X → ℝ) (n : ℕ) (N : ValidHist (Y := Y) n) :
    iidHistDist W θ n N =
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N),
        iidTupleDist W θ n y := rfl

/-- Under a discrete Markov kernel and $\theta \in \Delta_X$, `iidHistDist W θ n` is a
probability distribution on `ValidHist n`. -/
theorem isProbDist_iidHistDist [Fintype X] [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {θ : X → ℝ} (hθ : θ ∈ SimplexSet) (n : ℕ) :
    IsProbDist (iidHistDist W θ n) :=
  isProbDist_pushforward (isProbDist_iidTupleDist hW hθ n) tupleToHist

/-- Expectation identity relating sums over `ValidHist n` under `iidHistDist` to sums over
tuples under `iidTupleDist`. -/
lemma sum_iidHistDist_mul [Fintype X] [Fintype Y] [DecidableEq Y] {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (W : X → Y → ℝ) (θ : X → ℝ) (n : ℕ) (F : ValidHist (Y := Y) n → E) :
    ∑ N : ValidHist (Y := Y) n, iidHistDist W θ n N • F N =
      ∑ y : Fin n → Y, iidTupleDist W θ n y • F (tupleToHist y) := by
  simp only [iidHistDist_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := tupleToHist) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hy ↦ by
    rw [(Finset.mem_filter.mp hy).2]

/-- Squared $\ell^2$ estimation risk $\mathbb{E}_\theta\|\widehat\theta - \theta\|_2^2$ under
the i.i.d. multinomial shuffled-histogram law. -/
noncomputable def histRisk [Fintype X] [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) (n : ℕ)
    (θ : X → ℝ) (est : ValidHist (Y := Y) n → X → ℝ) : ℝ :=
  ∑ N : ValidHist (Y := Y) n, iidHistDist W θ n N * ∑ x : X, (est N x - θ x) ^ 2

/-- Unfolding formula for `histRisk`. -/
lemma histRisk_def [Fintype X] [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) (n : ℕ)
    (θ : X → ℝ) (est : ValidHist (Y := Y) n → X → ℝ) : histRisk W n θ est =
      ∑ N : ValidHist (Y := Y) n, iidHistDist W θ n N * ∑ x : X, (est N x - θ x) ^ 2 := rfl

/-- Nonnegativity of `histRisk` for $\theta \in \Delta_X$. -/
lemma histRisk_nonneg [Fintype X] [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {n : ℕ} {θ : X → ℝ} (hθ : θ ∈ SimplexSet)
    (est : ValidHist (Y := Y) n → X → ℝ) : 0 ≤ histRisk W n θ est := by
  have hH := isProbDist_iidHistDist hW hθ n
  exact Finset.sum_nonneg fun N _ ↦
    mul_nonneg (hH.nonneg N) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Boundedness above of the simplex risk range `{histRisk W n θ est | θ ∈ SimplexSet}`. -/
lemma bddAbove_histRisk_simplex [Fintype X] [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (n : ℕ) (est : ValidHist (Y := Y) n → X → ℝ) :
    BddAbove {r : ℝ | ∃ θ ∈ SimplexSet, r = histRisk W n θ est} := by
  refine ⟨∑ N : ValidHist (Y := Y) n, ∑ x : X, (|est N x| + 1) ^ 2, ?_⟩
  rintro r ⟨θ, hθ, rfl⟩
  have hH := isProbDist_iidHistDist hW hθ n; have hθp := mem_simplexSet_iff.mp hθ
  refine Finset.sum_le_sum fun N _ ↦ ?_
  have hsq : ∑ x : X, (est N x - θ x) ^ 2 ≤ ∑ x : X, (|est N x| + 1) ^ 2 := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hθx : |θ x| ≤ 1 := abs_le.mpr ⟨by linarith [hθp.nonneg x], hθp.le_one x⟩
    rw [← sq_abs (est N x - θ x)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  exact (mul_le_mul (hH.le_one N) hsq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    zero_le_one).trans_eq (one_mul _)

end MultinomialModel

/-! ### Simplex Tangent Space and Fisher Information -/

section TangentAndFisher

variable {Y : Type*} {d : ℕ}

/-- The tangent subspace $T_d = \{u \in \mathbb{R}^d : \sum_{x=1}^d u_x = 0\}$ of the probability
simplex $\Delta_d$. -/
def tangentSubspace (d : ℕ) : Submodule ℝ (Fin d → ℝ) where
  carrier := {u | ∑ x : Fin d, u x = 0}
  zero_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *; linarith
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    rw [ha, mul_zero]

/-- Membership characterization for `tangentSubspace`. -/
@[simp, grind =] lemma mem_tangentSubspace_iff {u : Fin d → ℝ} :
    u ∈ tangentSubspace d ↔ ∑ x : Fin d, u x = 0 := by rfl

/-- Orthogonal projection matrix $P_T = I_d - \frac{1}{d}\mathbf{1}\mathbf{1}^\top$ onto
$T_d$. -/
noncomputable def tangentProj (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (1 / (d : ℝ)) • Matrix.of (fun _ _ ↦ 1)

/-- Unfolding formula for `tangentProj`. -/
lemma tangentProj_def (d : ℕ) :
    tangentProj d = 1 - (1 / (d : ℝ)) • Matrix.of (fun _ _ ↦ 1) := rfl

/-- Entrywise evaluation of `tangentProj`. -/
@[simp, grind =] lemma tangentProj_apply (d : ℕ) (i j : Fin d) :
    tangentProj d i j = (if i = j then 1 else 0) - 1 / (d : ℝ) := by
  simp [tangentProj_def, Matrix.one_apply]

/-- Symmetry of `tangentProj`. -/
lemma isSymm_tangentProj (d : ℕ) : (tangentProj d).IsSymm := by ext i j; simp [eq_comm]

/-- `tangentProj d` acts as the identity on `tangentSubspace d`. -/
lemma tangentProj_mulVec_of_mem {u : Fin d → ℝ} (hu : u ∈ tangentSubspace d) :
    tangentProj d *ᵥ u = u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, tangentProj_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
    mem_tangentSubspace_iff.mp hu, mul_zero, sub_zero]

/-- The image of `tangentProj d` lies in `tangentSubspace d` when $1 \le d$. -/
lemma mulVec_tangentProj_mem (hd : 1 ≤ d) (w : Fin d → ℝ) :
    tangentProj d *ᵥ w ∈ tangentSubspace d := by
  rw [mem_tangentSubspace_iff]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Matrix.mulVec, dotProduct, tangentProj_apply, sub_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun x _ ↦ by field_simp [hd0]; ring

/-- Idempotence of `tangentProj d` when $1 \le d$. -/
lemma tangentProj_mul_tangentProj (hd : 1 ≤ d) :
    tangentProj d * tangentProj d = tangentProj d := by
  ext i j
  have hcol := congr_fun (tangentProj_mulVec_of_mem
    (mulVec_tangentProj_mem hd (Pi.single j 1))) i
  simpa [Matrix.mulVec_mulVec, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ] using hcol

/-- Fisher information matrix $I_\theta(W) = n P_T W \mathrm{diag}(q_\theta)^{-1} W^\top P_T$ on
$\mathbb{R}^d$ restricted to $T_d$. -/
noncomputable def channelFisherMatrix [Fintype Y] (W : Fin d → Y → ℝ) (θ : Fin d → ℝ)
    (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ) • (tangentProj d *
    (Matrix.of fun x x' : Fin d ↦ ∑ y : Y, W x y * W x' y / marginalOutputDist W θ y) *
    tangentProj d)

/-- Unfolding formula for `channelFisherMatrix`. -/
lemma channelFisherMatrix_def [Fintype Y] (W : Fin d → Y → ℝ) (θ : Fin d → ℝ) (n : ℕ) :
    channelFisherMatrix W θ n = (n : ℝ) • (tangentProj d *
      (Matrix.of fun x x' : Fin d ↦ ∑ y : Y, W x y * W x' y / marginalOutputDist W θ y) *
      tangentProj d) := rfl

/-- Symmetry of `channelFisherMatrix`. -/
lemma isSymm_channelFisherMatrix [Fintype Y] (W : Fin d → Y → ℝ) (θ : Fin d → ℝ) (n : ℕ) :
    (channelFisherMatrix W θ n).IsSymm := by
  let A : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun x x' : Fin d ↦ ∑ y : Y, W x y * W x' y / marginalOutputDist W θ y
  have hA : Aᵀ = A := by ext i j; simp [A, mul_comm]
  rw [channelFisherMatrix_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, (isSymm_tangentProj d).eq, hA, Matrix.mul_assoc]

/-- Hermitian symmetry of `channelFisherMatrix` over $\mathbb{R}$. -/
lemma isHermitian_channelFisherMatrix [Fintype Y] (W : Fin d → Y → ℝ) (θ : Fin d → ℝ)
    (n : ℕ) : (channelFisherMatrix W θ n).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using isSymm_channelFisherMatrix W θ n

/-- Exact bilinear form of `channelFisherMatrix` on `tangentSubspace d`. -/
theorem dotProduct_mulVec_channelFisherMatrix [Fintype Y] (W : Fin d → Y → ℝ) (θ : Fin d → ℝ)
    (n : ℕ) {u v : Fin d → ℝ} (hu : u ∈ tangentSubspace d) (hv : v ∈ tangentSubspace d) :
    u ⬝ᵥ (channelFisherMatrix W θ n *ᵥ v) =
      (n : ℝ) * ∑ y : Y, (∑ x : Fin d, u x * W x y) * (∑ x' : Fin d, v x' * W x' y) /
        marginalOutputDist W θ y := by
  have hleft : u ᵥ* tangentProj d = u := by
    rw [← Matrix.mulVec_transpose, (isSymm_tangentProj d).eq, tangentProj_mulVec_of_mem hu]
  rw [channelFisherMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, tangentProj_mulVec_of_mem hv,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hleft]
  congr 1
  calc
    ∑ x : Fin d, u x *
        ∑ x' : Fin d, (∑ y : Y, W x y * W x' y / marginalOutputDist W θ y) * v x'
      = ∑ x : Fin d, ∑ x' : Fin d, ∑ y : Y,
          u x * (W x y * W x' y / marginalOutputDist W θ y * v x') := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ x : Fin d, ∑ y : Y, ∑ x' : Fin d,
          u x * (W x y * W x' y / marginalOutputDist W θ y * v x') :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ y : Y, ∑ x : Fin d, ∑ x' : Fin d,
          u x * (W x y * W x' y / marginalOutputDist W θ y * v x') :=
        Finset.sum_comm
    _ = ∑ y : Y, (∑ x : Fin d, u x * W x y) * (∑ x' : Fin d, v x' * W x' y) /
          marginalOutputDist W θ y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ by ring

/-- Exact quadratic form of `channelFisherMatrix` on `tangentSubspace d`. -/
theorem dotProduct_mulVec_channelFisherMatrix_self [Fintype Y] (W : Fin d → Y → ℝ)
    (θ : Fin d → ℝ) (n : ℕ) {u : Fin d → ℝ} (hu : u ∈ tangentSubspace d) :
    u ⬝ᵥ (channelFisherMatrix W θ n *ᵥ u) =
      (n : ℝ) * ∑ y : Y, (∑ x : Fin d, u x * W x y) ^ 2 / marginalOutputDist W θ y := by
  simpa [sq] using dotProduct_mulVec_channelFisherMatrix W θ n hu hu

/-- Positive semidefiniteness of `channelFisherMatrix W θ n` whenever $q_\theta \ge 0$. -/
theorem posSemidef_channelFisherMatrix [Fintype Y] {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {θ : Fin d → ℝ} (hθ : θ ∈ SimplexSet) (n : ℕ) :
    (channelFisherMatrix W θ n).PosSemidef := by
  by_cases hd : 1 ≤ d
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_channelFisherMatrix W θ n)
      fun u ↦ ?_
    let Pu : Fin d → ℝ := tangentProj d *ᵥ u
    have h1 : channelFisherMatrix W θ n *ᵥ Pu = channelFisherMatrix W θ n *ᵥ u := by
      simp only [channelFisherMatrix_def, Matrix.smul_mulVec, Pu, ← Matrix.mulVec_mulVec,
        tangentProj_mulVec_of_mem (mulVec_tangentProj_mem hd u)]
    have h2 : u ᵥ* channelFisherMatrix W θ n = Pu ᵥ* channelFisherMatrix W θ n := by
      rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose,
        (isSymm_channelFisherMatrix W θ n).eq, h1]
    have hPu_quad : u ⬝ᵥ (channelFisherMatrix W θ n *ᵥ u) =
        Pu ⬝ᵥ (channelFisherMatrix W θ n *ᵥ Pu) := by
      rw [Matrix.dotProduct_mulVec, h2, ← Matrix.dotProduct_mulVec, h1]
    rw [star_trivial, hPu_quad,
      dotProduct_mulVec_channelFisherMatrix_self W θ n (mulVec_tangentProj_mem hd u)]
    have hq := isProbDist_marginalOutputDist hW hθ
    exact mul_nonneg (Nat.cast_nonneg n)
      (Finset.sum_nonneg fun y _ ↦ div_nonneg (sq_nonneg _) (hq.nonneg y))
  · have hd0 : d = 0 := by omega
    subst hd0
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_channelFisherMatrix W θ n)
      fun _ ↦ by simp [dotProduct]

/-- Local unbiasedness of a histogram estimator `est` at $\theta_0$ in tangent directions $T_d$:
$\mathbb{E}_{\theta_0}[\widehat\theta] = \theta_0$ and
$\left.\frac{d}{dt}\mathbb{E}_{\theta_0 + t v}[\widehat\theta]\right|_{t=0} = v$ for every
$v \in T_d$. -/
def LocallyUnbiasedAt [Fintype Y] [DecidableEq Y] (W : Fin d → Y → ℝ) (n : ℕ)
    (θ₀ : Fin d → ℝ) (est : ValidHist (Y := Y) n → Fin d → ℝ) : Prop :=
  (∑ N : ValidHist (Y := Y) n, iidHistDist W θ₀ n N • est N = θ₀) ∧
    ∀ v ∈ tangentSubspace d,
      HasDerivAt (fun t : ℝ ↦ ∑ N : ValidHist (Y := Y) n, iidHistDist W (θ₀ + t • v) n N • est N)
        v 0

/-- Unfolding formula for `LocallyUnbiasedAt`. -/
lemma locallyUnbiasedAt_def [Fintype Y] [DecidableEq Y] (W : Fin d → Y → ℝ) (n : ℕ)
    (θ₀ : Fin d → ℝ) (est : ValidHist (Y := Y) n → Fin d → ℝ) :
    LocallyUnbiasedAt W n θ₀ est =
      ((∑ N : ValidHist (Y := Y) n, iidHistDist W θ₀ n N • est N = θ₀) ∧
        ∀ v ∈ tangentSubspace d, HasDerivAt
          (fun t : ℝ ↦ ∑ N : ValidHist (Y := Y) n, iidHistDist W (θ₀ + t • v) n N • est N)
          v 0) := rfl

/-- Characterization of `LocallyUnbiasedAt`. -/
@[simp, grind =] lemma locallyUnbiasedAt_iff [Fintype Y] [DecidableEq Y] {W : Fin d → Y → ℝ}
    {n : ℕ} {θ₀ : Fin d → ℝ} {est : ValidHist (Y := Y) n → Fin d → ℝ} :
    LocallyUnbiasedAt W n θ₀ est ↔
      (∑ N : ValidHist (Y := Y) n, iidHistDist W θ₀ n N • est N = θ₀) ∧
        ∀ v ∈ tangentSubspace d, HasDerivAt
          (fun t : ℝ ↦ ∑ N : ValidHist (Y := Y) n, iidHistDist W (θ₀ + t • v) n N • est N)
          v 0 := Iff.rfl

end TangentAndFisher

end Papers.arxiv_2603_18080
