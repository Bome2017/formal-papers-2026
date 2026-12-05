module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binghui Peng,
   "A Resolution of the SS--RS--GD Inequalities", arXiv:2607.22620 (v1),
   https://arxiv.org/abs/2607.22620. Original paper copyright (c) 2026 Binghui Peng,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Order

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# SGD and Gradient Descent Epoch Operators and Symmetry Properties

This module defines the single-epoch ordered matrix product $P_\sigma$ along a permutation
$\sigma \in \mathfrak{S}_n$, the single-epoch shuffled average $R$, the full-batch average $G$,
and the $K$-epoch expected-iterate operators $W_{\mathrm{SS}}$, $W_{\mathrm{RS}}$, and
$W_{\mathrm{GD}}$ for single-shuffle SGD, random-reshuffle SGD, and full-batch gradient descent on
quadratic finite sums, together with the Yun--Sra--Jadbabaie SS--RS--GD conjecture statement,
permutation-reversal symmetry and even-power positive-semidefiniteness lemmas, and spectral-norm
versus Loewner-order bridge lemmas on real square matrices.

## Main declarations

* `Papers.arxiv_2607_22620.permRev`: reversal $\sigma^{\mathrm{rev}}(j) = \sigma(n - 1 - j)$ of a
  permutation of `Fin n`.
* `Papers.arxiv_2607_22620.permProd`, `Papers.arxiv_2607_22620.shufAvg`,
  `Papers.arxiv_2607_22620.gradAvg`: ordered epoch product $P_\sigma$, single-epoch shuffled
  average $R = \frac{1}{n!}\sum_\sigma P_\sigma$, and full-batch average $G = \frac{1}{n}\sum_i
  A_i$.
* `Papers.arxiv_2607_22620.singleShuffleOp`, `Papers.arxiv_2607_22620.randomReshuffleOp`,
  `Papers.arxiv_2607_22620.gradDescentOp`: the $K$-epoch operators $W_{\mathrm{SS}}$,
  $W_{\mathrm{RS}} = R^K$, and $W_{\mathrm{GD}} = G^{nK}$.
* `Papers.arxiv_2607_22620.ssRsGdConjecture`: the Yun--Sra--Jadbabaie SS--RS--GD conjecture
  statement.
* `Papers.arxiv_2607_22620.transpose_permProd`, `Papers.arxiv_2607_22620.isSymm_shufAvg`,
  `Papers.arxiv_2607_22620.isSymm_singleShuffleOp`, `Papers.arxiv_2607_22620.isSymm_gradAvg`,
  `Papers.arxiv_2607_22620.isSymm_randomReshuffleOp`,
  `Papers.arxiv_2607_22620.isSymm_gradDescentOp`,
  `Papers.arxiv_2607_22620.IsSymm.even_pow_nonneg`,
  `Papers.arxiv_2607_22620.randomReshuffleOp_nonneg_of_even`,
  `Papers.arxiv_2607_22620.gradDescentOp_nonneg_of_even`,
  `Papers.arxiv_2607_22620.exists_isSymm_not_isSymm_permProd`: symmetry of the averaged operators,
  non-symmetry witness for an individual product $P_\sigma$, and positive-semidefiniteness of even
  powers.
* `Papers.arxiv_2607_22620.IsSymm.l2_opNorm_pow`,
  `Papers.arxiv_2607_22620.IsSymm.abs_le_l2_opNorm_of_isRoot_charpoly`,
  `Papers.arxiv_2607_22620.l2_opNorm_le_of_loewner_bounds`,
  `Papers.arxiv_2607_22620.l2_opNorm_le_of_nonneg_of_le_smul_one`,
  `Papers.arxiv_2607_22620.IsSymm.loewner_bounds_of_l2_opNorm_le`,
  `Papers.arxiv_2607_22620.l2_opNorm_reindex`: Euclidean spectral norm power, characteristic-root,
  Loewner-interval, and reindexing bridge lemmas on `Matrix ι ι ℝ`.

## Source correspondence

* `arXiv:2607.22620v1`, Section 1 (eq. (1)): `Papers.arxiv_2607_22620.permProd`,
  `Papers.arxiv_2607_22620.singleShuffleOp`, `Papers.arxiv_2607_22620.randomReshuffleOp`,
  `Papers.arxiv_2607_22620.gradDescentOp`.
* `arXiv:2607.22620v1`, Conjecture 1 (eq. (2)):
  `Papers.arxiv_2607_22620.ssRsGdConjecture`, `Papers.arxiv_2607_22620.ssRsGdConjecture_def`.
* `arXiv:2607.22620v1`, Section 2 (Setup): `Papers.arxiv_2607_22620.shufAvg`,
  `Papers.arxiv_2607_22620.gradAvg`, and spectral-norm / Loewner-order conventions
  (`Papers.arxiv_2607_22620.IsSymm.l2_opNorm_pow`,
  `Papers.arxiv_2607_22620.IsSymm.abs_le_l2_opNorm_of_isRoot_charpoly`,
  `Papers.arxiv_2607_22620.l2_opNorm_le_of_loewner_bounds`,
  `Papers.arxiv_2607_22620.l2_opNorm_le_of_nonneg_of_le_smul_one`,
  `Papers.arxiv_2607_22620.IsSymm.loewner_bounds_of_l2_opNorm_le`,
  `Papers.arxiv_2607_22620.l2_opNorm_reindex`).
* `arXiv:2607.22620v1`, Lemma 4: `Papers.arxiv_2607_22620.permRev`,
  `Papers.arxiv_2607_22620.transpose_permProd`, `Papers.arxiv_2607_22620.isSymm_shufAvg`,
  `Papers.arxiv_2607_22620.isSymm_singleShuffleOp`, `Papers.arxiv_2607_22620.isSymm_gradAvg`,
  `Papers.arxiv_2607_22620.isSymm_randomReshuffleOp`,
  `Papers.arxiv_2607_22620.isSymm_gradDescentOp`,
  `Papers.arxiv_2607_22620.IsSymm.even_pow_nonneg`,
  `Papers.arxiv_2607_22620.randomReshuffleOp_nonneg_of_even`,
  `Papers.arxiv_2607_22620.gradDescentOp_nonneg_of_even`,
  `Papers.arxiv_2607_22620.exists_isSymm_not_isSymm_permProd`.
-/

public section

namespace Papers.arxiv_2607_22620

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### Reversal of a permutation -/

section PermRev

variable {n : ℕ}

/-- Reversal of a permutation `σ` of `Fin n`, mapping each index `j` to `σ j.rev`. -/
def permRev (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  σ * Fin.revPerm

/-- Definitional expansion of `Papers.arxiv_2607_22620.permRev` as right multiplication by
`Fin.revPerm`. -/
theorem permRev_def (σ : Equiv.Perm (Fin n)) : permRev σ = σ * Fin.revPerm := by
  rfl

/-- Applying `Papers.arxiv_2607_22620.permRev σ` at index `j` evaluates `σ` at the reversed index
`j.rev`. -/
@[simp, grind =]
theorem permRev_apply (σ : Equiv.Perm (Fin n)) (j : Fin n) : permRev σ j = σ j.rev := by
  rfl

/-- Reversing a permutation twice returns the original permutation. -/
@[simp]
theorem permRev_permRev (σ : Equiv.Perm (Fin n)) : permRev (permRev σ) = σ := by
  ext j
  simp

/-- Permutation reversal on `Equiv.Perm (Fin n)` is an involution. -/
theorem permRev_involutive : Function.Involutive (permRev (n := n)) :=
  permRev_permRev

end PermRev

/-! ### Full-batch average -/

section GradAvg

/-- The arithmetic mean $G = \frac{1}{n} \sum_{i=0}^{n-1} A_i$ of `n` real square matrices. -/
noncomputable def gradAvg {n : ℕ} {ι : Type*} (A : Fin n → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, A i

/-- Definitional expansion of `Papers.arxiv_2607_22620.gradAvg`. -/
theorem gradAvg_def {n : ℕ} {ι : Type*} (A : Fin n → Matrix ι ι ℝ) :
    gradAvg A = (n : ℝ)⁻¹ • ∑ i : Fin n, A i := by
  rfl

/-- The arithmetic mean of a single matrix `A : Fin 1 → Matrix ι ι ℝ` equals `A 0`. -/
theorem gradAvg_fin_one {ι : Type*} (A : Fin 1 → Matrix ι ι ℝ) : gradAvg A = A 0 := by
  simp [gradAvg_def]

/-- `Papers.arxiv_2607_22620.gradAvg` is homogeneous of degree `1` under scalar multiplication. -/
theorem gradAvg_smul {n : ℕ} {ι : Type*} (c : ℝ) (A : Fin n → Matrix ι ι ℝ) :
    gradAvg (fun i ↦ c • A i) = c • gradAvg A := by
  rw [gradAvg_def, gradAvg_def, ← Finset.smul_sum, smul_comm]

/-- Reindexing rows and columns by `e` commutes with `Papers.arxiv_2607_22620.gradAvg`. -/
theorem gradAvg_reindex {n : ℕ} {ι κ : Type*} (e : ι ≃ κ) (A : Fin n → Matrix ι ι ℝ) :
    gradAvg (fun i ↦ Matrix.reindex e e (A i)) = Matrix.reindex e e (gradAvg A) := by
  ext i j
  simp [gradAvg_def, Matrix.sum_apply, Finset.mul_sum]

end GradAvg

/-! ### Epoch product and SGD / GD operators -/

section EpochOperators

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma list_prod_map_smul (c : ℝ) :
    ∀ l : List (Matrix ι ι ℝ), (l.map (c • ·)).prod = (c ^ l.length) • l.prod
  | [] => by simp
  | M :: l => by
    rw [List.map_cons, List.prod_cons, List.length_cons, List.prod_cons,
      list_prod_map_smul c l, smul_mul_smul_comm, ← pow_succ']

/-- Ordered matrix product $P_\sigma = A_{\sigma(0)} A_{\sigma(1)} \cdots A_{\sigma(n-1)}$ along a
permutation `σ` of `Fin n`. -/
def permProd (A : Fin n → Matrix ι ι ℝ) (σ : Equiv.Perm (Fin n)) : Matrix ι ι ℝ :=
  (List.ofFn fun j : Fin n ↦ A (σ j)).prod

/-- Definitional expansion of `Papers.arxiv_2607_22620.permProd` as the product of `List.ofFn`. -/
theorem permProd_def (A : Fin n → Matrix ι ι ℝ) (σ : Equiv.Perm (Fin n)) :
    permProd A σ = (List.ofFn fun j : Fin n ↦ A (σ j)).prod := by
  rfl

/-- Over zero factors (`n = 0`), the ordered epoch product is the identity matrix. -/
@[simp]
theorem permProd_zero (A : Fin 0 → Matrix ι ι ℝ) (σ : Equiv.Perm (Fin 0)) :
    permProd A σ = 1 := by
  simp [permProd_def]

/-- Over one factor (`n = 1`), the ordered epoch product equals `A 0`. -/
theorem permProd_fin_one (A : Fin 1 → Matrix ι ι ℝ) (σ : Equiv.Perm (Fin 1)) :
    permProd A σ = A 0 := by
  simp [permProd_def, Fin.eq_zero (σ 0)]

/-- Over two factors (`n = 2`), `permProd A σ = A (σ 0) * A (σ 1)`. -/
theorem permProd_fin_two (A : Fin 2 → Matrix ι ι ℝ) (σ : Equiv.Perm (Fin 2)) :
    permProd A σ = A (σ 0) * A (σ 1) := by
  simp [permProd_def, List.ofFn_succ]

/-- Over three factors (`n = 3`), `permProd A σ = A (σ 0) * A (σ 1) * A (σ 2)`. -/
theorem permProd_fin_three (A : Fin 3 → Matrix ι ι ℝ) (σ : Equiv.Perm (Fin 3)) :
    permProd A σ = A (σ 0) * A (σ 1) * A (σ 2) := by
  simp [permProd_def, List.ofFn_succ, Matrix.mul_assoc]

/-- Scaling every matrix `A i` by `c` scales `permProd A σ` by `c ^ n`. -/
theorem permProd_smul (c : ℝ) (A : Fin n → Matrix ι ι ℝ) (σ : Equiv.Perm (Fin n)) :
    permProd (fun i ↦ c • A i) σ = (c ^ n) • permProd A σ := by
  rw [permProd_def, permProd_def]
  have hmap : (List.ofFn fun j : Fin n ↦ c • A (σ j)) =
      (List.ofFn fun j : Fin n ↦ A (σ j)).map (c • ·) := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, list_prod_map_smul, List.length_ofFn]

/-- Reindexing rows and columns by `e` commutes with `Papers.arxiv_2607_22620.permProd`. -/
theorem permProd_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (A : Fin n → Matrix ι ι ℝ) (σ : Equiv.Perm (Fin n)) :
    permProd (fun i ↦ Matrix.reindex e e (A i)) σ = Matrix.reindex e e (permProd A σ) := by
  rw [permProd_def, permProd_def, ← Matrix.coe_reindexAlgEquiv ℝ ℝ e, map_list_prod,
    List.map_ofFn]
  rfl

/-- Single-epoch uniformly shuffled product average
$R = \frac{1}{n!} \sum_{\sigma \in \mathfrak{S}_n} P_\sigma$. -/
noncomputable def shufAvg (A : Fin n → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), permProd A σ

/-- Definitional expansion of `Papers.arxiv_2607_22620.shufAvg`. -/
theorem shufAvg_def (A : Fin n → Matrix ι ι ℝ) :
    shufAvg A = (n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), permProd A σ := by
  rfl

/-- Over zero factors (`n = 0`), the shuffled average `shufAvg A` is the identity matrix. -/
theorem shufAvg_zero (A : Fin 0 → Matrix ι ι ℝ) : shufAvg A = 1 := by
  simp [shufAvg_def]

/-- Over one factor (`n = 1`), the shuffled average `shufAvg A` equals `A 0`. -/
theorem shufAvg_fin_one (A : Fin 1 → Matrix ι ι ℝ) : shufAvg A = A 0 := by
  simp [shufAvg_def, permProd_fin_one]

/-- Scaling every matrix `A i` by `c` scales `shufAvg A` by `c ^ n`. -/
theorem shufAvg_smul (c : ℝ) (A : Fin n → Matrix ι ι ℝ) :
    shufAvg (fun i ↦ c • A i) = (c ^ n) • shufAvg A := by
  simp only [shufAvg_def, permProd_smul, ← Finset.smul_sum]
  rw [smul_comm]

/-- Reindexing rows and columns by `e` commutes with `Papers.arxiv_2607_22620.shufAvg`. -/
theorem shufAvg_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (A : Fin n → Matrix ι ι ℝ) :
    shufAvg (fun i ↦ Matrix.reindex e e (A i)) = Matrix.reindex e e (shufAvg A) := by
  rw [shufAvg_def, shufAvg_def]
  simp_rw [permProd_reindex]
  simp only [← Matrix.coe_reindexAlgEquiv ℝ ℝ e, map_smul, map_sum]

/-- Single-shuffle SGD `K`-epoch operator
$W_{\mathrm{SS}} = \frac{1}{n!} \sum_{\sigma \in \mathfrak{S}_n} P_\sigma^K$. -/
noncomputable def singleShuffleOp (A : Fin n → Matrix ι ι ℝ) (K : ℕ) : Matrix ι ι ℝ :=
  (n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), permProd A σ ^ K

/-- Definitional expansion of `Papers.arxiv_2607_22620.singleShuffleOp`. -/
theorem singleShuffleOp_def (A : Fin n → Matrix ι ι ℝ) (K : ℕ) :
    singleShuffleOp A K = (n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), permProd A σ ^ K := by
  rfl

/-- At `K = 0` epochs, `singleShuffleOp A 0` is the identity matrix. -/
@[simp]
theorem singleShuffleOp_zero (A : Fin n → Matrix ι ι ℝ) : singleShuffleOp A 0 = 1 := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [singleShuffleOp_def, Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hfac]

/-- At `K = 1` epoch, `singleShuffleOp A 1` coincides with `shufAvg A`. -/
@[simp]
theorem singleShuffleOp_one (A : Fin n → Matrix ι ι ℝ) : singleShuffleOp A 1 = shufAvg A := by
  simp [singleShuffleOp_def, shufAvg_def]

/-- Scaling every matrix `A i` by `c` scales `singleShuffleOp A K` by `c ^ (n * K)`. -/
theorem singleShuffleOp_smul (c : ℝ) (A : Fin n → Matrix ι ι ℝ) (K : ℕ) :
    singleShuffleOp (fun i ↦ c • A i) K = (c ^ (n * K)) • singleShuffleOp A K := by
  simp only [singleShuffleOp_def, permProd_smul, smul_pow, ← pow_mul, ← Finset.smul_sum]
  rw [smul_comm]

/-- Reindexing rows and columns by `e` commutes with `Papers.arxiv_2607_22620.singleShuffleOp`. -/
theorem singleShuffleOp_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (A : Fin n → Matrix ι ι ℝ) (K : ℕ) :
    singleShuffleOp (fun i ↦ Matrix.reindex e e (A i)) K =
      Matrix.reindex e e (singleShuffleOp A K) := by
  rw [singleShuffleOp_def, singleShuffleOp_def]
  simp_rw [permProd_reindex]
  simp only [← Matrix.coe_reindexAlgEquiv ℝ ℝ e, map_smul, map_sum, map_pow]

/-- Random-reshuffle SGD `K`-epoch operator
$W_{\mathrm{RS}} = R^K = \bigl(\frac{1}{n!} \sum_{\sigma \in \mathfrak{S}_n} P_\sigma\bigr)^K$. -/
noncomputable def randomReshuffleOp (A : Fin n → Matrix ι ι ℝ) (K : ℕ) : Matrix ι ι ℝ :=
  (shufAvg A) ^ K

/-- Definitional expansion of `Papers.arxiv_2607_22620.randomReshuffleOp`. -/
theorem randomReshuffleOp_def (A : Fin n → Matrix ι ι ℝ) (K : ℕ) :
    randomReshuffleOp A K = (shufAvg A) ^ K := by
  rfl

/-- At `K = 0` epochs, `randomReshuffleOp A 0` is the identity matrix. -/
@[simp]
theorem randomReshuffleOp_zero (A : Fin n → Matrix ι ι ℝ) : randomReshuffleOp A 0 = 1 := by
  rw [randomReshuffleOp_def, pow_zero]

/-- At `K = 1` epoch, `randomReshuffleOp A 1` coincides with `shufAvg A`. -/
@[simp]
theorem randomReshuffleOp_one (A : Fin n → Matrix ι ι ℝ) : randomReshuffleOp A 1 = shufAvg A := by
  rw [randomReshuffleOp_def, pow_one]

/-- Scaling every matrix `A i` by `c` scales `randomReshuffleOp A K` by `c ^ (n * K)`. -/
theorem randomReshuffleOp_smul (c : ℝ) (A : Fin n → Matrix ι ι ℝ) (K : ℕ) :
    randomReshuffleOp (fun i ↦ c • A i) K = (c ^ (n * K)) • randomReshuffleOp A K := by
  rw [randomReshuffleOp_def, shufAvg_smul, smul_pow, ← pow_mul, randomReshuffleOp_def]

/-- Reindexing rows and columns by `e` commutes with `Papers.arxiv_2607_22620.randomReshuffleOp`. -/
theorem randomReshuffleOp_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (A : Fin n → Matrix ι ι ℝ) (K : ℕ) :
    randomReshuffleOp (fun i ↦ Matrix.reindex e e (A i)) K =
      Matrix.reindex e e (randomReshuffleOp A K) := by
  rw [randomReshuffleOp_def, shufAvg_reindex, randomReshuffleOp_def,
    ← Matrix.coe_reindexAlgEquiv ℝ ℝ e, map_pow]

/-- Full-batch gradient descent `K`-epoch (`n * K`-step) operator
$W_{\mathrm{GD}} = G^{nK} = \bigl(\frac{1}{n} \sum_{i=0}^{n-1} A_i\bigr)^{nK}$. -/
noncomputable def gradDescentOp (A : Fin n → Matrix ι ι ℝ) (K : ℕ) : Matrix ι ι ℝ :=
  (gradAvg A) ^ (n * K)

/-- Definitional expansion of `Papers.arxiv_2607_22620.gradDescentOp`. -/
theorem gradDescentOp_def (A : Fin n → Matrix ι ι ℝ) (K : ℕ) :
    gradDescentOp A K = (gradAvg A) ^ (n * K) := by
  rfl

/-- At `K = 0` epochs, `gradDescentOp A 0` is the identity matrix. -/
@[simp]
theorem gradDescentOp_zero (A : Fin n → Matrix ι ι ℝ) : gradDescentOp A 0 = 1 := by
  simp [gradDescentOp_def]

/-- Scaling every matrix `A i` by `c` scales `gradDescentOp A K` by `c ^ (n * K)`. -/
theorem gradDescentOp_smul (c : ℝ) (A : Fin n → Matrix ι ι ℝ) (K : ℕ) :
    gradDescentOp (fun i ↦ c • A i) K = (c ^ (n * K)) • gradDescentOp A K := by
  rw [gradDescentOp_def, gradAvg_smul, smul_pow, gradDescentOp_def]

/-- Reindexing rows and columns by `e` commutes with `Papers.arxiv_2607_22620.gradDescentOp`. -/
theorem gradDescentOp_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (A : Fin n → Matrix ι ι ℝ) (K : ℕ) :
    gradDescentOp (fun i ↦ Matrix.reindex e e (A i)) K =
      Matrix.reindex e e (gradDescentOp A K) := by
  rw [gradDescentOp_def, gradAvg_reindex, gradDescentOp_def,
    ← Matrix.coe_reindexAlgEquiv ℝ ℝ e, map_pow]

end EpochOperators

/-! ### Yun--Sra--Jadbabaie SS--RS--GD Conjecture -/

/-- The Yun--Sra--Jadbabaie SS--RS--GD conjecture (COLT 2021): for every $n \ge 2$, $K \ge 1$,
and $d \ge 1$, there exists $\eta \in (0, 1]$ such that every family of real symmetric $d \times d$
matrices $A_i$ satisfying $(1 - \eta) I \preceq A_i \preceq I$ obeys
$\|W_{\mathrm{SS}}\| \le \|W_{\mathrm{RS}}\| \le \|W_{\mathrm{GD}}\|$ in the Euclidean spectral
norm. (Refuted at $(n, K, d) = (3, 2, 4)$.) -/
def ssRsGdConjecture : Prop :=
  ∀ (n K d : ℕ), 2 ≤ n → 1 ≤ K → 1 ≤ d →
    ∃ η ∈ Set.Ioc (0 : ℝ) 1,
      ∀ A : Fin n → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (A i).IsSymm) →
        (∀ i, (1 - η) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A i ∧ A i ≤ 1) →
        ‖singleShuffleOp A K‖ ≤ ‖randomReshuffleOp A K‖ ∧
          ‖randomReshuffleOp A K‖ ≤ ‖gradDescentOp A K‖

/-- Definitional unfolding of `Papers.arxiv_2607_22620.ssRsGdConjecture`. -/
theorem ssRsGdConjecture_def :
    ssRsGdConjecture =
      ∀ (n K d : ℕ), 2 ≤ n → 1 ≤ K → 1 ≤ d →
        ∃ η ∈ Set.Ioc (0 : ℝ) 1,
          ∀ A : Fin n → Matrix (Fin d) (Fin d) ℝ,
            (∀ i, (A i).IsSymm) →
            (∀ i, (1 - η) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A i ∧ A i ≤ 1) →
            ‖singleShuffleOp A K‖ ≤ ‖randomReshuffleOp A K‖ ∧
              ‖randomReshuffleOp A K‖ ≤ ‖gradDescentOp A K‖ := by
  rfl

/-! ### Symmetry and Even-Power Positivity -/

section SymmetryGradAvg

/-- If every `A i` is symmetric, then the full-batch average `gradAvg A` is symmetric. -/
theorem isSymm_gradAvg {n : ℕ} {ι : Type*} {A : Fin n → Matrix ι ι ℝ}
    (hA : ∀ i, (A i).IsSymm) : (gradAvg A).IsSymm := by
  rw [IsSymm, gradAvg_def, transpose_smul, transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (hA i).eq

end SymmetryGradAvg

section Symmetry

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For symmetric matrices `A i`, transposing the ordered product `permProd A σ` reverses the
permutation: `(permProd A σ)ᵀ = permProd A (permRev σ)`. -/
theorem transpose_permProd {A : Fin n → Matrix ι ι ℝ} (hA : ∀ i, (A i).IsSymm)
    (σ : Equiv.Perm (Fin n)) :
    (permProd A σ)ᵀ = permProd A (permRev σ) := by
  rw [permProd_def, permProd_def, transpose_list_prod]
  congr 1
  have hmap : (List.ofFn fun j : Fin n ↦ A (σ j)).map transpose =
      List.ofFn fun j : Fin n ↦ A (σ j) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun j ↦ (hA (σ j)).eq)
  rw [hmap]
  exact List.ext_getElem (by simp) fun i h₁ h₂ ↦ by
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, permRev_apply]
    congr 2
    ext
    simp [Fin.rev]
    omega

/-- If every `A i` is symmetric, then the single-epoch shuffled average `shufAvg A` is symmetric. -/
theorem isSymm_shufAvg {A : Fin n → Matrix ι ι ℝ} (hA : ∀ i, (A i).IsSymm) :
    (shufAvg A).IsSymm := by
  rw [IsSymm, shufAvg_def, transpose_smul, transpose_sum]
  congr 1
  calc
    ∑ σ : Equiv.Perm (Fin n), (permProd A σ)ᵀ
      = ∑ σ : Equiv.Perm (Fin n), permProd A (permRev σ) := by
        refine Finset.sum_congr rfl fun σ _ ↦ transpose_permProd hA σ
    _ = ∑ σ : Equiv.Perm (Fin n), permProd A σ :=
        permRev_involutive.bijective.sum_comp (fun σ ↦ permProd A σ)

/-- If every `A i` is symmetric, then the `K`-epoch single-shuffle operator `singleShuffleOp A K`
is symmetric. -/
theorem isSymm_singleShuffleOp {A : Fin n → Matrix ι ι ℝ} (hA : ∀ i, (A i).IsSymm) (K : ℕ) :
    (singleShuffleOp A K).IsSymm := by
  rw [IsSymm, singleShuffleOp_def, transpose_smul, transpose_sum]
  congr 1
  calc
    ∑ σ : Equiv.Perm (Fin n), (permProd A σ ^ K)ᵀ
      = ∑ σ : Equiv.Perm (Fin n), permProd A (permRev σ) ^ K := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [transpose_pow, transpose_permProd hA]
    _ = ∑ σ : Equiv.Perm (Fin n), permProd A σ ^ K :=
        permRev_involutive.bijective.sum_comp (fun σ ↦ permProd A σ ^ K)

/-- If every `A i` is symmetric, then the `K`-epoch random-reshuffle operator
`randomReshuffleOp A K` is symmetric. -/
theorem isSymm_randomReshuffleOp {A : Fin n → Matrix ι ι ℝ} (hA : ∀ i, (A i).IsSymm) (K : ℕ) :
    (randomReshuffleOp A K).IsSymm := by
  rw [randomReshuffleOp_def]
  exact (isSymm_shufAvg hA).pow K

/-- If every `A i` is symmetric, then the `K`-epoch gradient-descent operator
`gradDescentOp A K` is symmetric. -/
theorem isSymm_gradDescentOp {A : Fin n → Matrix ι ι ℝ} (hA : ∀ i, (A i).IsSymm) (K : ℕ) :
    (gradDescentOp A K).IsSymm := by
  rw [gradDescentOp_def]
  exact (isSymm_gradAvg hA).pow (n * K)

/-- Every even power of a real symmetric matrix is positive semidefinite in the Loewner order. -/
theorem IsSymm.even_pow_nonneg {M : Matrix ι ι ℝ} (hM : M.IsSymm) {m : ℕ} (hm : Even m) :
    0 ≤ M ^ m := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_add]
  have hMk : (M ^ k)ᴴ = M ^ k := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (hM.pow k).eq
  nth_rw 1 [← hMk]
  exact (posSemidef_conjTranspose_mul_self (M ^ k)).nonneg

/-- When `K` is even and each `A i` is symmetric, `randomReshuffleOp A K` is positive
semidefinite. -/
theorem randomReshuffleOp_nonneg_of_even {A : Fin n → Matrix ι ι ℝ} {K : ℕ}
    (hA : ∀ i, (A i).IsSymm) (hK : Even K) :
    0 ≤ randomReshuffleOp A K := by
  rw [randomReshuffleOp_def]
  exact IsSymm.even_pow_nonneg (isSymm_shufAvg hA) hK

/-- When `n * K` is even and each `A i` is symmetric, `gradDescentOp A K` is positive
semidefinite. -/
theorem gradDescentOp_nonneg_of_even {A : Fin n → Matrix ι ι ℝ} {K : ℕ}
    (hA : ∀ i, (A i).IsSymm) (hK : Even (n * K)) :
    0 ≤ gradDescentOp A K := by
  rw [gradDescentOp_def]
  exact IsSymm.even_pow_nonneg (isSymm_gradAvg hA) hK

/-- Two `2 × 2` real symmetric matrices need not commute, so an individual ordered epoch product
`permProd A 1` need not be symmetric even when every `A i` is symmetric. -/
theorem exists_isSymm_not_isSymm_permProd :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, (∀ i, (A i).IsSymm) ∧ ¬ (permProd A 1).IsSymm := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.diagonal ![1, 0], Matrix.of fun _ _ ↦ (1 : ℝ)]
  refine ⟨A, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isSymm_diagonal _
    · ext r s
      simp [A]
  · intro hsymm
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hsymm.eq
    simp [permProd_fin_two, A, Matrix.mul_apply, Fin.sum_univ_two] at h01

end Symmetry

/-! ### Spectral-Norm and Loewner-Order Bridge Lemmas -/

section SpectralLoewnerBridge

private lemma isSelfAdjoint_of_isSymm {α : Type*} {M : Matrix α α ℝ} (hM : M.IsSymm) :
    IsSelfAdjoint M := by
  rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hM.eq]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real symmetric matrix `M` and `1 ≤ k`, the Euclidean operator norm satisfies
`‖M ^ k‖ = ‖M‖ ^ k`. -/
theorem IsSymm.l2_opNorm_pow {M : Matrix ι ι ℝ} (hM : M.IsSymm) {k : ℕ} (hk : 1 ≤ k) :
    ‖M ^ k‖ = ‖M‖ ^ k := by
  exact CFC.norm_pow ℝ M k (Nat.one_le_iff_ne_zero.mp hk) (isSelfAdjoint_of_isSymm hM)

/-- Every real root `μ` of the characteristic polynomial of a real symmetric matrix `M` satisfies
`|μ| ≤ ‖M‖` in the Euclidean operator norm. -/
theorem IsSymm.abs_le_l2_opNorm_of_isRoot_charpoly {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {μ : ℝ} (hμ : M.charpoly.IsRoot μ) :
    |μ| ≤ ‖M‖ := by
  have hspec : μ ∈ spectrum ℝ M := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ
  simpa only [Real.norm_eq_abs] using
    IsometricContinuousFunctionalCalculus.norm_spectrum_le M hspec (isSelfAdjoint_of_isSymm hM)

/-- Two-sided Loewner bounds `-(c • 1) ≤ M` and `M ≤ c • 1` with `0 ≤ c` imply `‖M‖ ≤ c` in the
Euclidean operator norm. -/
theorem l2_opNorm_le_of_loewner_bounds {M : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hlo : -(c • (1 : Matrix ι ι ℝ)) ≤ M) (hhi : M ≤ c • 1) :
    ‖M‖ ≤ c := by
  have hMs : IsSelfAdjoint M := by
    have hc1 : IsSelfAdjoint (c • (1 : Matrix ι ι ℝ)) := isSelfAdjoint_of_isSymm (isSymm_one.smul c)
    have hdiff : IsSelfAdjoint (c • 1 - M) :=
      isHermitian_iff_isSelfAdjoint.mp (Matrix.le_iff.mp hhi).isHermitian
    simpa only [sub_sub_cancel] using hc1.sub hdiff
  have hlo' : algebraMap ℝ (Matrix ι ι ℝ) (-c) ≤ M := by
    simpa only [Algebra.algebraMap_eq_smul_one, neg_smul] using hlo
  have hhi' : M ≤ algebraMap ℝ (Matrix ι ι ℝ) c := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hhi
  rw [← cfc_id' ℝ M hMs]
  refine norm_cfc_le hc fun t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(algebraMap_le_iff_le_spectrum hMs).mp hlo' t ht,
    (le_algebraMap_iff_spectrum_le hMs).mp hhi' t ht⟩

/-- For a positive-semidefinite matrix `0 ≤ M`, the upper Loewner bound `M ≤ c • 1` with `0 ≤ c`
implies `‖M‖ ≤ c` in the Euclidean operator norm. -/
theorem l2_opNorm_le_of_nonneg_of_le_smul_one {M : Matrix ι ι ℝ} (hM : 0 ≤ M)
    {c : ℝ} (hc : 0 ≤ c) (hhi : M ≤ c • 1) :
    ‖M‖ ≤ c := by
  have hc1 : 0 ≤ c • (1 : Matrix ι ι ℝ) := (PosSemidef.one.smul hc).nonneg
  exact l2_opNorm_le_of_loewner_bounds hc ((neg_nonpos.mpr hc1).trans hM) hhi

/-- For a real symmetric matrix `M`, a Euclidean operator norm bound `‖M‖ ≤ c` yields the
two-sided Loewner order bounds `-(c • 1) ≤ M` and `M ≤ c • 1`. -/
theorem IsSymm.loewner_bounds_of_l2_opNorm_le {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {c : ℝ} (hc : ‖M‖ ≤ c) :
    -(c • (1 : Matrix ι ι ℝ)) ≤ M ∧ M ≤ c • 1 := by
  have hMs : IsSelfAdjoint M := isSelfAdjoint_of_isSymm hM
  have hspec : ∀ t ∈ spectrum ℝ M, |t| ≤ c := fun t ht ↦ by
    have hle := IsometricContinuousFunctionalCalculus.norm_spectrum_le M ht hMs
    rw [Real.norm_eq_abs] at hle
    exact hle.trans hc
  refine ⟨?_, ?_⟩
  · have hlo : algebraMap ℝ (Matrix ι ι ℝ) (-c) ≤ M :=
      (algebraMap_le_iff_le_spectrum hMs).mpr fun t ht ↦ (abs_le.mp (hspec t ht)).1
    simpa only [Algebra.algebraMap_eq_smul_one, neg_smul] using hlo
  · have hhi : M ≤ algebraMap ℝ (Matrix ι ι ℝ) c :=
      (le_algebraMap_iff_spectrum_le hMs).mpr fun t ht ↦ (abs_le.mp (hspec t ht)).2
    simpa only [Algebra.algebraMap_eq_smul_one] using hhi

private lemma l2_opNorm_reindex_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℝ) :
    ‖Matrix.reindex e e M‖ ≤ ‖M‖ := by
  rw [cstar_norm_def, cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let y : EuclideanSpace ℝ α := WithLp.toLp 2 (fun i ↦ x.ofLp (e i))
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact e.sum_comp (fun k ↦ ‖x.ofLp k‖ ^ 2)
  have happly_norm :
      ‖toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex e e M) x‖ =
        ‖toEuclideanCLM (𝕜 := ℝ) M y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hmul : ∀ k : β,
        ((Matrix.reindex e e M) *ᵥ x.ofLp) k = (M *ᵥ y.ofLp) (e.symm k) := fun k ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, y]
      exact (e.sum_comp (fun j ↦ M (e.symm k) (e.symm j) * x.ofLp j)).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ by simp)
    simp only [ofLp_toEuclideanCLM, hmul]
    exact e.symm.sum_comp (fun i ↦ ‖(M *ᵥ y.ofLp) i‖ ^ 2)
  rw [happly_norm, ← hy_norm]
  exact (toEuclideanCLM (𝕜 := ℝ) M).le_opNorm y

/-- Reindexing rows and columns by a bijection `e : ι ≃ κ` preserves the Euclidean operator norm. -/
theorem l2_opNorm_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (M : Matrix ι ι ℝ) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  refine le_antisymm (l2_opNorm_reindex_le e M) ?_
  have hsymm : Matrix.reindex e.symm e.symm (Matrix.reindex e e M) = M := by
    ext i j
    simp
  simpa only [hsymm] using l2_opNorm_reindex_le e.symm (Matrix.reindex e e M)

end SpectralLoewnerBridge

end Papers.arxiv_2607_22620
