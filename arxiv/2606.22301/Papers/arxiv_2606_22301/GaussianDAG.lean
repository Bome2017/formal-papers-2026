module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Siqi Na, "Differentiable
   Conditional Mutual Information for Multi-Terminal Linear Gaussian Wireless Networks",
   arXiv:2606.22301 (v1), https://arxiv.org/abs/2606.22301v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Linear Gaussian DAG Model and K-Recursion

This module formalizes Section II of Wadayama and Na (`arXiv:2606.22301v1`):
the topologically ordered linear Gaussian directed acyclic graph (Gaussian-DAG)
model, multiplicative edge factorizations with controllable design parameters and
shared fan-out factors, the topological-order `K`-recursion for all node-pair
covariances, equivalence with the global structural-equation covariance formula
`(I - A)⁻¹ Σ_noise (I - A)⁻ᴴ`, and propagation of positive definiteness to
extracted support covariance matrices.

## Main declarations

- `LinearGaussianDAG`: topologically ordered linear Gaussian DAG on `Fin M`
  with `K < M` user-input roots, node dimensions `d`, root joint covariance
  `Σ_R`, parent sets `Pa(j)`, edge matrices `A_{ji}`, and noise covariances `Σ_j`.
- `EdgeFactorChain`: multiplicative factorization `A_{ji}^{(1)} ⋯ A_{ji}^{(L_{ji})}`
  of an edge matrix into `L_{ji} ≥ 1` factors, including shared controllable
  relay factors `relayOutgoingFactorization`.
- `LinearGaussianDAG.kBlock`: the `K`-recursion computing all node-pair
  covariances `K_{jk}` in topological order.
- `LinearGaussianDAG.one_sub_globalEdgeMat_mul_globalCov_mul_conjTranspose`:
  structural-equation identity `(I - A) K_V (I - A)ᴴ = Σ_noise`.
- `LinearGaussianDAG.globalCov_eq_inv_mul_noiseCov_mul_conjTranspose`:
  closed-form global covariance `K_V = (I - A)⁻¹ Σ_noise (I - A)⁻ᴴ`.
- `LinearGaussianDAG.globalCov_posDef` and `LinearGaussianDAG.supportCov_posDef`:
  positive definiteness of the global covariance and every support sub-block
  `Σ_{S,S}` when the root and noise covariances are positive definite.

## Source correspondence

- Section II-B (`sec:krec_review`), equations `(1)`--`(4)` (`eq:struct_eq`,
  `eq:edge_factor`, `eq:design_param`, `eq:krec`), and Remarks `1`--`2`
  (`rem:krec_proof`, `rem:complexity`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22301

open scoped Matrix ComplexOrder

/-- A topologically ordered linear Gaussian directed acyclic graph (`Gaussian-DAG`)
on `M` nodes `0, ..., M - 1`, where the first `K` nodes (`r < K`) are user-input
roots and the remaining nodes (`K ≤ j`) obey linear structural equations with
independent additive circular complex Gaussian noise. -/
structure LinearGaussianDAG (M K : ℕ) (d : Fin M → ℕ) where
  /-- At least one non-root node exists (`K < M`). -/
  hK : K < M
  /-- Parent index set `Pa(j)` of each node `j`. -/
  parents : Fin M → Finset (Fin M)
  /-- Root nodes (`r < K`) have no parents. -/
  parents_root : ∀ {r : Fin M}, r.val < K → parents r = ∅
  /-- Topological ordering: parents of non-root nodes have strictly smaller indices. -/
  parents_lt : ∀ {j : Fin M}, K ≤ j.val → ∀ i ∈ parents j, i.val < j.val
  /-- Joint root covariance blocks `Σ_{r,r'}` for `r, r' < K`. -/
  rootCov : ∀ (r r' : Fin M), r.val < K → r'.val < K → Matrix (Fin (d r)) (Fin (d r')) ℂ
  /-- Hermitian symmetry `Σ_{r,r'}ᴴ = Σ_{r',r}` of the joint root covariance. -/
  rootCov_herm : ∀ (r r' : Fin M) (hr : r.val < K) (hr' : r'.val < K),
    (rootCov r r' hr hr')ᴴ = rootCov r' r hr' hr
  /-- Edge gain matrices `A_{ji} ∈ ℂ^{d_j × d_i}`. -/
  edgeMat : ∀ (j i : Fin M), Matrix (Fin (d j)) (Fin (d i)) ℂ
  /-- Non-edges carry zero gain matrix (`i ∉ Pa(j) → A_{ji} = 0`). -/
  edgeMat_eq_zero_of_not_mem : ∀ {j i : Fin M}, i ∉ parents j → edgeMat j i = 0
  /-- Additive noise covariances `Σ_j` at non-root nodes `K ≤ j`. -/
  noiseCov : ∀ (j : Fin M), K ≤ j.val → Matrix (Fin (d j)) (Fin (d j)) ℂ
  /-- Each non-root noise covariance `Σ_j` is Hermitian. -/
  noiseCov_herm : ∀ (j : Fin M) (hj : K ≤ j.val), (noiseCov j hj).IsHermitian

/-- Multiplicative factorization `A_{ji}^{(1)} ⋯ A_{ji}^{(L_{ji})}` of an edge matrix
into `L_{ji} ≥ 1` composable complex matrix factors. -/
inductive EdgeFactorChain : ℕ → ℕ → Type
  /-- Single-factor edge matrix (`L = 1`). -/
  | single {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) : EdgeFactorChain p q
  /-- Prepending a left factor `M` to a chain of `L ≥ 1` factors. -/
  | cons {p r q : ℕ} (M : Matrix (Fin p) (Fin r) ℂ) (rest : EdgeFactorChain r q) :
      EdgeFactorChain p q

namespace EdgeFactorChain

/-- Number of matrix factors `L ≥ 1` in an `EdgeFactorChain`. -/
def length : {p q : ℕ} → EdgeFactorChain p q → ℕ
  | _, _, single _ => 1
  | _, _, cons _ rest => 1 + rest.length

/-- Evaluates the ordered matrix product `A^{(1)} ⋯ A^{(L)}`. -/
def eval : {p q : ℕ} → EdgeFactorChain p q → Matrix (Fin p) (Fin q) ℂ
  | _, _, single M => M
  | _, _, cons M rest => M * rest.eval

@[simp]
theorem length_single {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) :
    (single M).length = 1 := (rfl)

@[simp]
theorem length_cons {p r q : ℕ} (M : Matrix (Fin p) (Fin r) ℂ) (rest : EdgeFactorChain r q) :
    (cons M rest).length = 1 + rest.length := (rfl)

@[simp]
theorem eval_single {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) :
    (single M).eval = M := (rfl)

@[simp]
theorem eval_cons {p r q : ℕ} (M : Matrix (Fin p) (Fin r) ℂ) (rest : EdgeFactorChain r q) :
    (cons M rest).eval = M * rest.eval := (rfl)

theorem one_le_length {p q : ℕ} (c : EdgeFactorChain p q) : 1 ≤ c.length := by
  cases c <;> simp [length]

end EdgeFactorChain

/-- Two-factor edge decomposition `A_{ji} = H_{ji} F_i` modeling a shared controllable
relay or precoding matrix `F_i` cascading into fixed channel `H_{ji}`. -/
def relayOutgoingFactorization {p r q : ℕ}
    (H : Matrix (Fin p) (Fin r) ℂ) (F : Matrix (Fin r) (Fin q) ℂ) :
    EdgeFactorChain p q :=
  EdgeFactorChain.cons H (EdgeFactorChain.single F)

theorem relayOutgoingFactorization_def {p r q : ℕ}
    (H : Matrix (Fin p) (Fin r) ℂ) (F : Matrix (Fin r) (Fin q) ℂ) :
    relayOutgoingFactorization H F = EdgeFactorChain.cons H (EdgeFactorChain.single F) := (rfl)

@[simp]
theorem relayOutgoingFactorization_eval {p r q : ℕ}
    (H : Matrix (Fin p) (Fin r) ℂ) (F : Matrix (Fin r) (Fin q) ℂ) :
    (relayOutgoingFactorization H F).eval = H * F := by
  simp [relayOutgoingFactorization]

/-- Heterogeneous design parameter family `Θ = {Θ_k}_{k ∈ ι}` where each controllable matrix
has shape `rowDim k × colDim k` (Section II-B1, equation `(3)` `eq:design_param`). -/
abbrev DesignParams {ι : Type*} (rowDim colDim : ι → ℕ) :=
  ∀ k : ι, Matrix (Fin (rowDim k)) (Fin (colDim k)) ℂ

/-- Edge-by-edge multiplicative factorization of a `LinearGaussianDAG` parameterized by
heterogeneous controllable design matrices `Θ : DesignParams rowDim colDim` (`(2)`--`(3)`). -/
structure ParametricEdgeFactorization {M K : ℕ} {d : Fin M → ℕ}
    (G : LinearGaussianDAG M K d) {ι : Type*} (rowDim colDim : ι → ℕ) where
  /-- Edge factor chain as a function of the controllable design parameters `Θ`. -/
  factors : ∀ (j i : Fin M), DesignParams rowDim colDim → EdgeFactorChain (d j) (d i)
  /-- Non-edge factor chains vanish identically for every `Θ`. -/
  eval_zero_of_not_mem : ∀ {j i : Fin M} (Θ : DesignParams rowDim colDim),
    i ∉ G.parents j → (factors j i Θ).eval = 0
  /-- Consistency with `G.edgeMat` at the nominal parameter vector `nominal`. -/
  nominal : DesignParams rowDim colDim
  /-- At `nominal`, evaluating each factor chain reproduces `G.edgeMat j i`. -/
  eval_nominal : ∀ (j i : Fin M), (factors j i nominal).eval = G.edgeMat j i

/-- Evaluates a `ParametricEdgeFactorization` at design parameter `Θ` into a new
`LinearGaussianDAG` holding `parents`, `rootCov`, and `noiseCov` fixed (Section II-B1). -/
def ParametricEdgeFactorization.dagAt {M K : ℕ} {d : Fin M → ℕ} {G : LinearGaussianDAG M K d}
    {ι : Type*} {rowDim colDim : ι → ℕ} (P : ParametricEdgeFactorization G rowDim colDim)
    (Θ : DesignParams rowDim colDim) : LinearGaussianDAG M K d where
  hK := G.hK
  parents := G.parents
  parents_root := G.parents_root
  parents_lt := G.parents_lt
  rootCov := G.rootCov
  rootCov_herm := G.rootCov_herm
  edgeMat j i := (P.factors j i Θ).eval
  edgeMat_eq_zero_of_not_mem := P.eval_zero_of_not_mem Θ
  noiseCov := G.noiseCov
  noiseCov_herm := G.noiseCov_herm

@[simp]
theorem ParametricEdgeFactorization.dagAt_parents {M K : ℕ} {d : Fin M → ℕ}
    {G : LinearGaussianDAG M K d} {ι : Type*} {rowDim colDim : ι → ℕ}
    (P : ParametricEdgeFactorization G rowDim colDim) (Θ : DesignParams rowDim colDim) :
    (P.dagAt Θ).parents = G.parents := (rfl)

@[simp]
theorem ParametricEdgeFactorization.dagAt_edgeMat {M K : ℕ} {d : Fin M → ℕ}
    {G : LinearGaussianDAG M K d} {ι : Type*} {rowDim colDim : ι → ℕ}
    (P : ParametricEdgeFactorization G rowDim colDim) (Θ : DesignParams rowDim colDim)
    (j i : Fin M) :
    (P.dagAt Θ).edgeMat j i = (P.factors j i Θ).eval := (rfl)

@[simp]
theorem ParametricEdgeFactorization.dagAt_rootCov {M K : ℕ} {d : Fin M → ℕ}
    {G : LinearGaussianDAG M K d} {ι : Type*} {rowDim colDim : ι → ℕ}
    (P : ParametricEdgeFactorization G rowDim colDim) (Θ : DesignParams rowDim colDim)
    (r r' : Fin M) (hr : r.val < K) (hr' : r'.val < K) :
    (P.dagAt Θ).rootCov r r' hr hr' = G.rootCov r r' hr hr' := (rfl)

@[simp]
theorem ParametricEdgeFactorization.dagAt_noiseCov {M K : ℕ} {d : Fin M → ℕ}
    {G : LinearGaussianDAG M K d} {ι : Type*} {rowDim colDim : ι → ℕ}
    (P : ParametricEdgeFactorization G rowDim colDim) (Θ : DesignParams rowDim colDim)
    (j : Fin M) (hj : K ≤ j.val) :
    (P.dagAt Θ).noiseCov j hj = G.noiseCov j hj := (rfl)

namespace LinearGaussianDAG

variable {M K : ℕ} {d : Fin M → ℕ}

/-- Node-pair covariance block `K_{jk} ∈ ℂ^{d_j × d_k}` produced by the topological-order
`K`-recursion of Section II-B3 (`eq:krec`). -/
def kBlock (G : LinearGaussianDAG M K d) (j k : Fin M) : Matrix (Fin (d j)) (Fin (d k)) ℂ :=
  if hkj : k.val ≤ j.val then
    if hj : j.val < K then
      G.rootCov j k hj (lt_of_le_of_lt hkj hj)
    else
      let hjK : K ≤ j.val := Nat.not_lt.mp hj
      if hk : k.val < j.val then
        ∑ i ∈ (G.parents j).attach, G.edgeMat j i.1 * G.kBlock i.1 k
      else
        have hjk_eq : j = k := Fin.ext (Nat.le_antisymm hkj (Nat.not_lt.mp hk)).symm
        hjk_eq ▸
          (∑ i ∈ (G.parents j).attach, ∑ i' ∈ (G.parents j).attach,
            G.edgeMat j i.1 * G.kBlock i.1 i'.1 * (G.edgeMat j i'.1)ᴴ +
          G.noiseCov j hjK)
  else
    (G.kBlock k j)ᴴ
termination_by (max j.val k.val, if k.val ≤ j.val then 0 else 1)
decreasing_by
  · apply Prod.Lex.left
    have hi : i.1.val < j.val := G.parents_lt hjK i.1 i.2
    rw [Nat.max_eq_left hkj]
    exact max_lt hi hk
  · apply Prod.Lex.left
    have hi : i.1.val < j.val := G.parents_lt hjK i.1 i.2
    have hi' : i'.1.val < j.val := G.parents_lt hjK i'.1 i'.2
    rw [Nat.max_eq_left hkj]
    exact max_lt hi hi'
  · have hjk_le : j.val ≤ k.val := Nat.le_of_not_ge hkj
    simp only [Nat.max_comm, hjk_le, hkj, ↓reduceIte]
    exact Prod.Lex.right _ Nat.zero_lt_one

/-- Base case of the `K`-recursion for any pair of root nodes `j, k < K`. -/
theorem kBlock_root (G : LinearGaussianDAG M K d) {j k : Fin M}
    (hj : j.val < K) (hk : k.val < K) :
    G.kBlock j k = G.rootCov j k hj hk := by
  rw [kBlock]
  split_ifs with hkj
  · rfl
  · have hjk : j.val ≤ k.val := Nat.le_of_not_ge hkj
    rw [kBlock]
    simp only [hjk, hk, ↓reduceDIte]
    exact G.rootCov_herm k j hk hj

/-- Cross-block step of the `K`-recursion for non-root `j` (`K ≤ j`) and `k < j`. -/
theorem kBlock_lt (G : LinearGaussianDAG M K d) {j k : Fin M}
    (hj : K ≤ j.val) (hk : k.val < j.val) :
    G.kBlock j k = ∑ i ∈ G.parents j, G.edgeMat j i * G.kBlock i k := by
  rw [kBlock]
  have hkj : k.val ≤ j.val := Nat.le_of_lt hk
  have hj_not_lt : ¬ j.val < K := Nat.not_lt.mpr hj
  simp only [hkj, ↓reduceDIte, hj_not_lt, hk]
  exact Finset.sum_attach (G.parents j) (fun i => G.edgeMat j i * G.kBlock i k)

/-- Self-block step of the `K`-recursion for non-root `j` (`K ≤ j`). -/
theorem kBlock_self (G : LinearGaussianDAG M K d) {j : Fin M} (hj : K ≤ j.val) :
    G.kBlock j j =
      ∑ i ∈ G.parents j, ∑ i' ∈ G.parents j,
        G.edgeMat j i * G.kBlock i i' * (G.edgeMat j i')ᴴ +
      G.noiseCov j hj := by
  rw [kBlock]
  have hj_not_lt : ¬ j.val < K := Nat.not_lt.mpr hj
  simp only [le_refl, ↓reduceDIte, hj_not_lt, lt_irrefl]
  rw [Finset.sum_attach (G.parents j)
    (fun i => ∑ i' ∈ (G.parents j).attach,
      G.edgeMat j i * G.kBlock i i'.1 * (G.edgeMat j i'.1)ᴴ)]
  refine congrArg (· + G.noiseCov j hj) (Finset.sum_congr rfl fun i _ => ?_)
  exact Finset.sum_attach (G.parents j)
    (fun i' => G.edgeMat j i * G.kBlock i i' * (G.edgeMat j i')ᴴ)

/-- Hermitian-flip symmetry `K_{jk}ᴴ = K_{kj}` across all node pairs `j, k`. -/
theorem kBlock_conjTranspose (G : LinearGaussianDAG M K d) (j k : Fin M) :
    (G.kBlock j k)ᴴ = G.kBlock k j := by
  rcases lt_trichotomy j.val k.val with hjk | heq | hkj
  · have hkj_not : ¬ k.val ≤ j.val := Nat.not_le.mpr hjk
    rw [kBlock]
    simp only [hkj_not, ↓reduceDIte, Matrix.conjTranspose_conjTranspose]
  · have h_eq : j = k := Fin.ext heq
    subst h_eq
    by_cases hj : j.val < K
    · rw [G.kBlock_root hj hj, G.rootCov_herm j j hj hj]
    · have hjK : K ≤ j.val := Nat.not_lt.mp hj
      rw [G.kBlock_self hjK, Matrix.conjTranspose_add, G.noiseCov_herm j hjK]
      congr 1
      rw [Matrix.conjTranspose_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [G.kBlock_conjTranspose]
  · have hjk_not : ¬ j.val ≤ k.val := Nat.not_le.mpr hkj
    conv_rhs => rw [kBlock]; simp only [hjk_not, ↓reduceDIte]
termination_by (max j.val k.val, if k.val ≤ j.val then 0 else 1)
decreasing_by
  · apply Prod.Lex.left
    have hi : i.val < j.val := G.parents_lt hjK i ‹_›
    have hi' : i'.val < j.val := G.parents_lt hjK i' ‹_›
    exact lt_of_lt_of_le (max_lt hi hi') (Nat.le_max_left _ _)

/-- General structural-equation row identity for any non-root node `j` (`K ≤ j`) and
any node `k` with `k.val ≤ j.val`. -/
theorem kBlock_nonroot_row (G : LinearGaussianDAG M K d) {j k : Fin M}
    (hj : K ≤ j.val) (hkj : k.val ≤ j.val) :
    G.kBlock j k =
      ∑ i ∈ G.parents j, G.edgeMat j i * G.kBlock i k +
        if h : j = k then h ▸ G.noiseCov j hj else 0 := by
  rcases eq_or_lt_of_le hkj with heq | hlt
  · have hjk : j = k := Fin.ext heq.symm
    subst hjk
    rw [G.kBlock_self hj]
    simp only [↓reduceDIte]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i.val < j.val := G.parents_lt hj i hi
    rw [← G.kBlock_conjTranspose j i, G.kBlock_lt hj hij, Matrix.conjTranspose_sum,
      Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Matrix.conjTranspose_mul, G.kBlock_conjTranspose, Matrix.mul_assoc]
  · have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hlt
    rw [G.kBlock_lt hj hlt]
    simp [hne]

/-- Stacked coordinate index type `(j, r)` across all nodes `j : Fin M` and local
coordinates `r : Fin (d j)`. -/
abbrev NodeIdx (d : Fin M → ℕ) := Σ j : Fin M, Fin (d j)

/-- Global stacked covariance matrix `K_V = [K_{jk}]_{j,k ∈ V}`. -/
def globalCov (G : LinearGaussianDAG M K d) : Matrix (NodeIdx d) (NodeIdx d) ℂ :=
  fun u v => G.kBlock u.1 v.1 u.2 v.2

@[simp]
theorem globalCov_apply (G : LinearGaussianDAG M K d) (u v : NodeIdx d) :
    G.globalCov u v = G.kBlock u.1 v.1 u.2 v.2 := (rfl)

/-- Global stacked edge-gain matrix `A` with `(j, i)` block `A_{ji}`. -/
def globalEdgeMat (G : LinearGaussianDAG M K d) : Matrix (NodeIdx d) (NodeIdx d) ℂ :=
  fun u v => G.edgeMat u.1 v.1 u.2 v.2

@[simp]
theorem globalEdgeMat_apply (G : LinearGaussianDAG M K d) (u v : NodeIdx d) :
    G.globalEdgeMat u v = G.edgeMat u.1 v.1 u.2 v.2 := (rfl)

/-- Global block-diagonal source-and-noise covariance `Σ_noise = diag(Σ_R, {Σ_j}_{j ∉ R})`. -/
def globalNoiseCov (G : LinearGaussianDAG M K d) : Matrix (NodeIdx d) (NodeIdx d) ℂ :=
  fun u v =>
    if hu : u.1.val < K then
      if hv : v.1.val < K then G.rootCov u.1 v.1 hu hv u.2 v.2 else 0
    else if h : u.1 = v.1 then
      G.noiseCov u.1 (Nat.not_lt.mp hu) u.2 (h ▸ v.2)
    else 0

@[simp]
theorem globalNoiseCov_apply (G : LinearGaussianDAG M K d) (u v : NodeIdx d) :
    G.globalNoiseCov u v =
      if hu : u.1.val < K then
        if hv : v.1.val < K then G.rootCov u.1 v.1 hu hv u.2 v.2 else 0
      else if h : u.1 = v.1 then
        G.noiseCov u.1 (Nat.not_lt.mp hu) u.2 (h ▸ v.2)
      else 0 := (rfl)

theorem globalCov_isHermitian (G : LinearGaussianDAG M K d) : G.globalCov.IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, globalCov]
  have h := congrFun (congrFun (G.kBlock_conjTranspose v.1 u.1) u.2) v.2
  simpa [Matrix.conjTranspose_apply] using h

theorem globalNoiseCov_isHermitian (G : LinearGaussianDAG M K d) :
    G.globalNoiseCov.IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, globalNoiseCov]
  by_cases hv : v.1.val < K <;> by_cases hu : u.1.val < K
  · simp only [hv, hu, ↓reduceDIte]
    have h := congrFun (congrFun (G.rootCov_herm v.1 u.1 hv hu) u.2) v.2
    simpa [Matrix.conjTranspose_apply] using h
  · have hne : u.1 ≠ v.1 := fun h => hu (h ▸ hv)
    simp [hv, hu, hne]
  · have hne : v.1 ≠ u.1 := fun h => hv (h ▸ hu)
    simp [hv, hu, hne]
  · simp only [hv, hu, ↓reduceDIte]
    by_cases huv : v.1 = u.1
    · cases u with | mk u1 u2 =>
      cases v with | mk v1 v2 =>
      dsimp at huv
      subst huv
      simp only [↓reduceDIte]
      have h := congrFun (congrFun (G.noiseCov_herm v1 (Nat.not_lt.mp hv)) u2) v2
      simpa [Matrix.conjTranspose_apply] using h
    · have hvu : u.1 ≠ v.1 := Ne.symm huv
      simp [huv, hvu]

/-- Block `(j, k)` formula for `(I - A) * K_V`. -/
private theorem one_sub_globalEdgeMat_mul_globalCov_apply (G : LinearGaussianDAG M K d)
    (u v : NodeIdx d) :
    ((1 - G.globalEdgeMat) * G.globalCov) u v =
      (G.kBlock u.1 v.1 - ∑ i ∈ G.parents u.1, G.edgeMat u.1 i * G.kBlock i v.1) u.2 v.2 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
  simp only [globalCov, Matrix.sub_apply, Matrix.sum_apply]
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp only [globalEdgeMat, globalCov]
  symm
  refine Finset.sum_subset (Finset.subset_univ (G.parents u.1)) fun i _ hi => ?_
  rw [G.edgeMat_eq_zero_of_not_mem hi]
  simp

/-- Structural-equation covariance identity `(I - A) K_V (I - A)ᴴ = Σ_noise`
(Section II-B3 and Remark 1 `rem:krec_proof`). -/
theorem one_sub_globalEdgeMat_mul_globalCov_mul_conjTranspose (G : LinearGaussianDAG M K d) :
    (1 - G.globalEdgeMat) * G.globalCov * (1 - G.globalEdgeMat)ᴴ = G.globalNoiseCov := by
  let L : Matrix (NodeIdx d) (NodeIdx d) ℂ := 1 - G.globalEdgeMat
  change L * G.globalCov * Lᴴ = G.globalNoiseCov
  have hL_herm : (L * G.globalCov * Lᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, G.globalCov_isHermitian.eq, Matrix.mul_assoc]
  have h_lower : ∀ (u v : NodeIdx d), v.1.val ≤ u.1.val →
      (L * G.globalCov * Lᴴ) u v = G.globalNoiseCov u v := by
    intro u v hvu
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    have h_inner : ∀ (w : NodeIdx d),
        Lᴴ w v = (if w = v then 1 else 0) - star (G.edgeMat v.1 w.1 v.2 w.2) := by
      intro w
      dsimp [L]
      simp [Matrix.one_apply, globalEdgeMat, eq_comm]
    by_cases hvK : v.1.val < K
    · have hv_par : G.parents v.1 = ∅ := G.parents_root hvK
      have h_col : ∀ (w : NodeIdx d), Lᴴ w v = if w = v then 1 else 0 := by
        intro w
        rw [h_inner,
          G.edgeMat_eq_zero_of_not_mem (by rw [hv_par]; exact Finset.notMem_empty _)]
        simp
      simp only [h_col, mul_ite, mul_one, mul_zero]
      dsimp [L]
      rw [← Fintype.sum_sigma (f := fun w : NodeIdx d =>
            if w = v then ((1 - G.globalEdgeMat) * G.globalCov) u w else 0),
        Finset.sum_ite_eq' Finset.univ v]
      simp only [Finset.mem_univ, ↓reduceIte, one_sub_globalEdgeMat_mul_globalCov_apply,
        globalNoiseCov]
      by_cases huK : u.1.val < K
      · simp only [huK, hvK, ↓reduceDIte, G.parents_root huK, Finset.sum_empty, sub_zero,
          G.kBlock_root huK hvK]
      · simp only [huK, ↓reduceDIte]
        have hu_ge : K ≤ u.1.val := Nat.not_lt.mp huK
        have huv_ne : u.1 ≠ v.1 := fun h => huK (h ▸ hvK)
        rw [G.kBlock_nonroot_row hu_ge hvu]
        simp [huv_ne]
    · have hv_ge : K ≤ v.1.val := Nat.not_lt.mp hvK
      have huK : ¬ u.1.val < K := fun h => hvK (lt_of_le_of_lt hvu h)
      have hu_ge : K ≤ u.1.val := Nat.not_lt.mp huK
      have h_term : ∀ (j : Fin M) (c : Fin (d j)),
          (L * G.globalCov) u ⟨j, c⟩ * Lᴴ ⟨j, c⟩ v =
            if hj_le : j.val ≤ v.1.val then
              (L * G.globalCov) u ⟨j, c⟩ * Lᴴ ⟨j, c⟩ v
            else 0 := by
        intro j c
        split_ifs with hj_le
        · rfl
        · have hj_gt : v.1.val < j.val := Nat.lt_of_not_ge hj_le
          have hj_not_mem : j ∉ G.parents v.1 := fun hmem =>
            not_lt_of_ge (le_of_lt (G.parents_lt hv_ge j hmem)) hj_gt
          have hvj_ne : (⟨j, c⟩ : NodeIdx d) ≠ v := by
            intro h
            have h1 : j.val = v.1.val := congrArg (fun x : NodeIdx d => x.1.val) h
            omega
          have hzero : Lᴴ ⟨j, c⟩ v = 0 := by
            rw [h_inner ⟨j, c⟩]
            have h1 : (if (⟨j, c⟩ : NodeIdx d) = v then (1 : ℂ) else 0) = 0 := by
              simp only [hvj_ne, ↓reduceIte]
            have h2 : G.edgeMat v.1 j = 0 := G.edgeMat_eq_zero_of_not_mem hj_not_mem
            rw [h1, h2, Matrix.zero_apply, star_zero, sub_self]
          rw [hzero, mul_zero]
      have h_sum_term :
          (∑ j : Fin M, ∑ c : Fin (d j), (L * G.globalCov) u ⟨j, c⟩ * Lᴴ ⟨j, c⟩ v) =
          ∑ j : Fin M, ∑ c : Fin (d j),
            if hj_le : j.val ≤ v.1.val then
              (L * G.globalCov) u ⟨j, c⟩ * Lᴴ ⟨j, c⟩ v
            else 0 :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => h_term j c
      rw [h_sum_term]
      rcases eq_or_lt_of_le hvu with heq | hlt
      · have huv_eq : u.1 = v.1 := Fin.ext heq.symm
        cases u with | mk u1 u2 =>
        cases v with | mk v1 v2 =>
        dsimp at huv_eq
        subst huv_eq
        simp only [globalNoiseCov, huK, ↓reduceDIte]
        have h_vanish : ∀ (j : Fin M) (c : Fin (d j)),
            (if hj_le : j.val ≤ u1.val then
              (L * G.globalCov) ⟨u1, u2⟩ ⟨j, c⟩ * Lᴴ ⟨j, c⟩ ⟨u1, v2⟩
            else 0) =
            if hju : j = u1 then
              G.noiseCov u1 hu_ge u2 (hju ▸ c) * Lᴴ ⟨u1, hju ▸ c⟩ ⟨u1, v2⟩
            else 0 := by
          intro j c
          split_ifs with hj_le hju
          · subst hju
            dsimp [L]
            rw [one_sub_globalEdgeMat_mul_globalCov_apply, G.kBlock_nonroot_row hu_ge le_rfl]
            simp
          · have hlt_ju : j.val < u1.val := lt_of_le_of_ne hj_le (Fin.val_ne_of_ne hju)
            dsimp [L]
            rw [one_sub_globalEdgeMat_mul_globalCov_apply,
              G.kBlock_nonroot_row hu_ge (le_of_lt hlt_ju)]
            simp [Ne.symm hju]
          · exfalso; exact hj_le (‹j = u1› ▸ le_rfl)
          · rfl
        simp_rw [h_vanish]
        rw [Finset.sum_eq_single u1]
        · simp only [↓reduceDIte]
          have h_diag_block : ∀ c : Fin (d u1),
              Lᴴ ⟨u1, c⟩ ⟨u1, v2⟩ = if c = v2 then 1 else 0 := by
            intro c
            rw [h_inner]
            have h_no_self : u1 ∉ G.parents u1 := fun h => lt_irrefl _ (G.parents_lt hu_ge u1 h)
            rw [G.edgeMat_eq_zero_of_not_mem h_no_self]
            by_cases hcv : c = v2
            · subst hcv; simp
            · have hne : (⟨u1, c⟩ : NodeIdx d) ≠ ⟨u1, v2⟩ :=
                fun h => hcv (eq_of_heq (Sigma.mk.inj h).2)
              simp [hcv, hne]
          simp_rw [h_diag_block, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq' Finset.univ v2]
          simp
        · intro j _ hju
          simp [hju]
        · intro hmem
          exact absurd (Finset.mem_univ u1) hmem
      · have huv_ne : u.1 ≠ v.1 := fun h => lt_irrefl _ (h ▸ hlt)
        simp only [globalNoiseCov, huK, ↓reduceDIte, huv_ne]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c _ => ?_
        split_ifs with hj_le
        · have hju_lt : j.val < u.1.val := lt_of_le_of_lt hj_le hlt
          have huj_ne : u.1 ≠ j := fun h => lt_irrefl _ (h ▸ hju_lt)
          dsimp [L]
          rw [one_sub_globalEdgeMat_mul_globalCov_apply,
            G.kBlock_nonroot_row hu_ge (le_of_lt hju_lt)]
          simp [huj_ne]
        · rfl
  ext u v
  rcases le_total v.1.val u.1.val with hvu | huv
  · exact h_lower u v hvu
  · have h1 := congrFun (congrFun hL_herm.eq u) v
    have h2 := congrFun (congrFun G.globalNoiseCov_isHermitian.eq u) v
    rw [← h1, ← h2]
    simp only [Matrix.conjTranspose_apply]
    exact congrArg star (h_lower v u huv)

/-- Strictly lower-triangular index bound for powers `A^t` of the global edge matrix. -/
private theorem globalEdgeMat_pow_eq_zero_of_not_add_le (G : LinearGaussianDAG M K d) :
    ∀ (t : ℕ) (u v : NodeIdx d), ¬ v.1.val + t ≤ u.1.val → (G.globalEdgeMat ^ t) u v = 0
  | 0, u, v, h => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs with huv
    · subst huv; simp at h
    · rfl
  | t + 1, u, v, h => by
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hvw : v.1.val + t ≤ w.1.val
    · have hwu_not : ¬ w.1.val < u.1.val := fun hwu => h (by omega)
      have h_not_par : w.1 ∉ G.parents u.1 := by
        intro hmem
        by_cases huK : u.1.val < K
        · rw [G.parents_root huK] at hmem; exact Finset.notMem_empty _ hmem
        · exact hwu_not (G.parents_lt (Nat.not_lt.mp huK) w.1 hmem)
      have h_edge : G.globalEdgeMat u w = 0 := by
        simp only [globalEdgeMat, G.edgeMat_eq_zero_of_not_mem h_not_par, Matrix.zero_apply]
      rw [h_edge, zero_mul]
    · rw [globalEdgeMat_pow_eq_zero_of_not_add_le G t w v hvw, mul_zero]

/-- Nilpotency `A^M = 0` of the strictly block-lower-triangular global edge matrix `A`. -/
theorem globalEdgeMat_pow_card_eq_zero (G : LinearGaussianDAG M K d) :
    G.globalEdgeMat ^ M = 0 := by
  ext u v
  simp only [Matrix.zero_apply]
  exact G.globalEdgeMat_pow_eq_zero_of_not_add_le M u v (by omega)

/-- Invertibility `IsUnit (I - A)` of the structural-equation system matrix `I - A`. -/
theorem isUnit_one_sub_globalEdgeMat (G : LinearGaussianDAG M K d) :
    IsUnit (1 - G.globalEdgeMat) := by
  let invA : Matrix (NodeIdx d) (NodeIdx d) ℂ := ∑ t ∈ Finset.range M, G.globalEdgeMat ^ t
  have h1 : (1 - G.globalEdgeMat) * invA = 1 := by
    have hgeom : (1 - G.globalEdgeMat) * invA = 1 - G.globalEdgeMat ^ M := by
      dsimp [invA]
      rw [Matrix.mul_sum]
      have hterm : ∀ t : ℕ, (1 - G.globalEdgeMat) * G.globalEdgeMat ^ t =
          G.globalEdgeMat ^ t - G.globalEdgeMat ^ (t + 1) := fun t => by
        rw [sub_mul, one_mul, ← pow_succ']
      simp_rw [hterm]
      rw [Finset.sum_range_sub' (fun t => G.globalEdgeMat ^ t) M, pow_zero]
    rw [hgeom, G.globalEdgeMat_pow_card_eq_zero, sub_zero]
  have h2 : invA * (1 - G.globalEdgeMat) = 1 := by
    have hgeom : invA * (1 - G.globalEdgeMat) = 1 - G.globalEdgeMat ^ M := by
      dsimp [invA]
      rw [Matrix.sum_mul]
      have hterm : ∀ t : ℕ, G.globalEdgeMat ^ t * (1 - G.globalEdgeMat) =
          G.globalEdgeMat ^ t - G.globalEdgeMat ^ (t + 1) := fun t => by
        rw [mul_sub, mul_one, ← pow_succ]
      simp_rw [hterm]
      rw [Finset.sum_range_sub' (fun t => G.globalEdgeMat ^ t) M, pow_zero]
    rw [hgeom, G.globalEdgeMat_pow_card_eq_zero, sub_zero]
  exact ⟨⟨1 - G.globalEdgeMat, invA, h1, h2⟩, rfl⟩

/-- Closed-form global covariance identity `K_V = (I - A)⁻¹ Σ_noise (I - A)⁻ᴴ`
(Section II-B3). -/
theorem globalCov_eq_inv_mul_noiseCov_mul_conjTranspose (G : LinearGaussianDAG M K d) :
    G.globalCov = (1 - G.globalEdgeMat)⁻¹ * G.globalNoiseCov * ((1 - G.globalEdgeMat)⁻¹)ᴴ := by
  have hu : IsUnit (1 - G.globalEdgeMat) := G.isUnit_one_sub_globalEdgeMat
  have h_id := G.one_sub_globalEdgeMat_mul_globalCov_mul_conjTranspose
  have hdet_unit : IsUnit (1 - G.globalEdgeMat).det :=
    hu.map (Matrix.detMonoidHom : Matrix (NodeIdx d) (NodeIdx d) ℂ →* ℂ)
  have hL : (1 - G.globalEdgeMat)⁻¹ * (1 - G.globalEdgeMat) = 1 :=
    Matrix.nonsing_inv_mul _ hdet_unit
  have hR : (1 - G.globalEdgeMat)ᴴ * ((1 - G.globalEdgeMat)⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hL, Matrix.conjTranspose_one]
  calc
    G.globalCov
        = ((1 - G.globalEdgeMat)⁻¹ * (1 - G.globalEdgeMat)) * G.globalCov *
            ((1 - G.globalEdgeMat)ᴴ * ((1 - G.globalEdgeMat)⁻¹)ᴴ) := by
          rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
    _ = (1 - G.globalEdgeMat)⁻¹ *
          ((1 - G.globalEdgeMat) * G.globalCov * (1 - G.globalEdgeMat)ᴴ) *
          ((1 - G.globalEdgeMat)⁻¹)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = (1 - G.globalEdgeMat)⁻¹ * G.globalNoiseCov * ((1 - G.globalEdgeMat)⁻¹)ᴴ := by
          rw [h_id]

/-- Positive semidefiniteness of `K_V` whenever `Σ_noise` is positive semidefinite. -/
theorem globalCov_posSemidef (G : LinearGaussianDAG M K d)
    (hnoise : G.globalNoiseCov.PosSemidef) :
    G.globalCov.PosSemidef := by
  rw [G.globalCov_eq_inv_mul_noiseCov_mul_conjTranspose]
  exact hnoise.mul_mul_conjTranspose_same _

/-- Positive definiteness of `K_V` whenever `Σ_noise` is positive definite
(Section III-A sufficient condition). -/
theorem globalCov_posDef (G : LinearGaussianDAG M K d)
    (hnoise : G.globalNoiseCov.PosDef) :
    G.globalCov.PosDef := by
  rw [G.globalCov_eq_inv_mul_noiseCov_mul_conjTranspose]
  have hu_inv : IsUnit (1 - G.globalEdgeMat)⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr G.isUnit_one_sub_globalEdgeMat
  exact hnoise.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hu_inv)

/-- Stacked root covariance matrix `Σ_R` on root nodes `{r : Fin M // r.val < K}`. -/
def stackedRootCov (G : LinearGaussianDAG M K d) :
    Matrix (Σ r : {r : Fin M // r.val < K}, Fin (d r.1))
           (Σ r : {r : Fin M // r.val < K}, Fin (d r.1)) ℂ :=
  fun u v => G.rootCov u.1.1 v.1.1 u.1.2 v.1.2 u.2 v.2

@[simp]
theorem stackedRootCov_apply (G : LinearGaussianDAG M K d)
    (u v : Σ r : {r : Fin M // r.val < K}, Fin (d r.1)) :
    G.stackedRootCov u v = G.rootCov u.1.1 v.1.1 u.1.2 v.1.2 u.2 v.2 := (rfl)

/-- Sufficient blockwise condition for `globalNoiseCov.PosDef`: `Σ_R ≻ 0` and every
non-root noise covariance `Σ_j ≻ 0` (Section III-A). -/
theorem globalNoiseCov_posDef_of_blocks (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosDef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosDef) :
    G.globalNoiseCov.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos G.globalNoiseCov_isHermitian fun x hx => ?_
  have h_quad_eq :
      star x ⬝ᵥ G.globalNoiseCov *ᵥ x =
      ∑ j : Fin M, ∑ c : Fin (d j), star (x ⟨j, c⟩) * (G.globalNoiseCov *ᵥ x) ⟨j, c⟩ := by
    simp only [dotProduct, Fintype.sum_sigma, Pi.star_apply]
  rw [h_quad_eq]
  have h_split :
      (∑ j : Fin M, ∑ c : Fin (d j),
        star (x ⟨j, c⟩) * (G.globalNoiseCov *ᵥ x) ⟨j, c⟩) =
      (∑ r : {r : Fin M // r.val < K}, ∑ c : Fin (d r.1),
        star (x ⟨r.1, c⟩) * (G.globalNoiseCov *ᵥ x) ⟨r.1, c⟩) +
      (∑ j : {j : Fin M // K ≤ j.val}, ∑ c : Fin (d j.1),
        star (x ⟨j.1, c⟩) * (G.globalNoiseCov *ᵥ x) ⟨j.1, c⟩) := by
    conv_rhs =>
      rw [← Finset.sum_subtype (p := fun j : Fin M => j.val < K)
            (Finset.univ.filter (fun j : Fin M => j.val < K))
            (fun _ => by simp)
            (fun j => ∑ c : Fin (d j), star (x ⟨j, c⟩) * (G.globalNoiseCov *ᵥ x) ⟨j, c⟩),
          ← Finset.sum_subtype (p := fun j : Fin M => K ≤ j.val)
            (Finset.univ.filter (fun j : Fin M => K ≤ j.val))
            (fun _ => by simp)
            (fun j => ∑ c : Fin (d j), star (x ⟨j, c⟩) * (G.globalNoiseCov *ᵥ x) ⟨j, c⟩)]
    have hcomp :
        (Finset.univ.filter (fun j : Fin M => K ≤ j.val)) =
        (Finset.univ.filter (fun j : Fin M => ¬ j.val < K)) := by
      ext j; simp
    rw [hcomp, Finset.sum_filter_add_sum_filter_not]
  rw [h_split]
  let xR : (Σ r : {r : Fin M // r.val < K}, Fin (d r.1)) → ℂ := fun u => x ⟨u.1.1, u.2⟩
  have h_root_quad :
      (∑ r : {r : Fin M // r.val < K}, ∑ c : Fin (d r.1),
        star (x ⟨r.1, c⟩) * (G.globalNoiseCov *ᵥ x) ⟨r.1, c⟩) =
      star xR ⬝ᵥ G.stackedRootCov *ᵥ xR := by
    simp only [dotProduct, Fintype.sum_sigma, Pi.star_apply]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    congr 1
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, globalNoiseCov, r.2, ↓reduceDIte,
      stackedRootCov, xR]
    have h_sub :
        (∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < K), ∑ c' : Fin (d j),
          (if hj : j.val < K then G.rootCov r.1 j r.2 hj c c' else 0) * x ⟨j, c'⟩) =
        ∑ a : {r // r.val < K}, ∑ c' : Fin (d a.1),
          G.rootCov r.1 a.1 r.2 a.2 c c' * x ⟨a.1, c'⟩ := by
      rw [Finset.sum_subtype (p := fun j : Fin M => j.val < K)
        (Finset.univ.filter (fun j : Fin M => j.val < K))
        (fun _ => by simp)
        (fun j => ∑ c' : Fin (d j),
          (if hj : j.val < K then G.rootCov r.1 j r.2 hj c c' else 0) * x ⟨j, c'⟩)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [a.2]
    rw [← h_sub]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]
  have h_noise_quad : ∀ (j : {j : Fin M // K ≤ j.val}),
      (∑ c : Fin (d j.1), star (x ⟨j.1, c⟩) * (G.globalNoiseCov *ᵥ x) ⟨j.1, c⟩) =
      star (fun c => x ⟨j.1, c⟩) ⬝ᵥ (G.noiseCov j.1 j.2 *ᵥ fun c => x ⟨j.1, c⟩) := by
    intro j
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    have hj_not_lt : ¬ j.1.val < K := Nat.not_lt.mpr j.2
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, globalNoiseCov, hj_not_lt, ↓reduceDIte]
    rw [Finset.sum_eq_single j.1]
    · simp
    · intro i _ hij
      have hji : j.1 ≠ i := Ne.symm hij
      simp [hji]
    · intro hmem; exact absurd (Finset.mem_univ j.1) hmem
  rw [h_root_quad]
  simp_rw [h_noise_quad]
  have hR_nonneg : 0 ≤ star xR ⬝ᵥ G.stackedRootCov *ᵥ xR :=
    hroot.posSemidef.dotProduct_mulVec_nonneg xR
  have hN_nonneg : ∀ j : {j : Fin M // K ≤ j.val},
      0 ≤ star (fun c => x ⟨j.1, c⟩) ⬝ᵥ (G.noiseCov j.1 j.2 *ᵥ fun c => x ⟨j.1, c⟩) := fun j =>
    (hnoise j.1 j.2).posSemidef.dotProduct_mulVec_nonneg _
  by_cases hxR : xR = 0
  · obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
    have hu_not_lt : ¬ u.1.val < K := by
      intro hlt
      have h0 := congrFun hxR ⟨⟨u.1, hlt⟩, u.2⟩
      exact hu h0
    let j₀ : {j : Fin M // K ≤ j.val} := ⟨u.1, Nat.not_lt.mp hu_not_lt⟩
    have h_vec_ne : (fun c => x ⟨j₀.1, c⟩) ≠ 0 := fun h0 => hu (congrFun h0 u.2)
    have h_pos :
        0 < star (fun c => x ⟨j₀.1, c⟩) ⬝ᵥ (G.noiseCov j₀.1 j₀.2 *ᵥ fun c => x ⟨j₀.1, c⟩) :=
      (hnoise j₀.1 j₀.2).dotProduct_mulVec_pos h_vec_ne
    have h_sum_pos :
        0 < ∑ j : {j : Fin M // K ≤ j.val},
          star (fun c => x ⟨j.1, c⟩) ⬝ᵥ (G.noiseCov j.1 j.2 *ᵥ fun c => x ⟨j.1, c⟩) :=
      Finset.sum_pos' (fun j _ => hN_nonneg j) ⟨j₀, Finset.mem_univ j₀, h_pos⟩
    exact add_pos_of_nonneg_of_pos hR_nonneg h_sum_pos
  · have hR_pos : 0 < star xR ⬝ᵥ G.stackedRootCov *ᵥ xR := hroot.dotProduct_mulVec_pos hxR
    have hN_sum_nonneg :
        0 ≤ ∑ j : {j : Fin M // K ≤ j.val},
          star (fun c => x ⟨j.1, c⟩) ⬝ᵥ (G.noiseCov j.1 j.2 *ᵥ fun c => x ⟨j.1, c⟩) :=
      Finset.sum_nonneg fun j _ => hN_nonneg j
    exact add_pos_of_pos_of_nonneg hR_pos hN_sum_nonneg

/-- Block extraction `Σ_{X,Y} = [K_{x_i y_j}]` for arbitrary indexed node collections
`eX : α → Fin M` and `eY : β → Fin M` (equation `(6)` `eq:block_extract`). -/
def blockExtract (G : LinearGaussianDAG M K d) {α β : Type*}
    (eX : α → Fin M) (eY : β → Fin M) :
    Matrix (Σ a : α, Fin (d (eX a))) (Σ b : β, Fin (d (eY b))) ℂ :=
  fun u v => G.kBlock (eX u.1) (eY v.1) u.2 v.2

theorem blockExtract_apply (G : LinearGaussianDAG M K d) {α β : Type*}
    (eX : α → Fin M) (eY : β → Fin M)
    (u : Σ a : α, Fin (d (eX a))) (v : Σ b : β, Fin (d (eY b))) :
    G.blockExtract eX eY u v = G.kBlock (eX u.1) (eY v.1) u.2 v.2 := (rfl)

theorem blockExtract_eq_submatrix (G : LinearGaussianDAG M K d) {α β : Type*}
    (eX : α → Fin M) (eY : β → Fin M) :
    G.blockExtract eX eY =
      G.globalCov.submatrix (fun u => ⟨eX u.1, u.2⟩) (fun v => ⟨eY v.1, v.2⟩) :=
  (rfl)

/-- No node is its own parent in a topologically ordered `LinearGaussianDAG`. -/
theorem not_mem_parents_self (G : LinearGaussianDAG M K d) (j : Fin M) : j ∉ G.parents j := by
  intro h
  by_cases hj : j.val < K
  · rw [G.parents_root hj] at h; exact Finset.notMem_empty _ h
  · exact lt_irrefl _ (G.parents_lt (Nat.not_lt.mp hj) j h)

/-- Positive definiteness of every extracted support covariance `Σ_{S,S}` for an
injective node ordering `eS : α → Fin M` whenever `K_V ≻ 0` (Section III-A). -/
theorem supportCov_posDef (G : LinearGaussianDAG M K d)
    (hK_pos : G.globalCov.PosDef) {α : Type*}
    {eS : α → Fin M} (heS : Function.Injective eS) :
    (G.blockExtract eS eS).PosDef := by
  rw [G.blockExtract_eq_submatrix]
  refine hK_pos.submatrix fun u v huv => ?_
  have h1 : eS u.1 = eS v.1 := congrArg Sigma.fst huv
  have ha : u.1 = v.1 := heS h1
  cases u with | mk a ua =>
  cases v with | mk b ub =>
  dsimp at ha
  subst ha
  cases huv
  rfl

/-- Invariance of support positive definiteness and determinant under node reordering
`σ : α ≃ β` (Section III-A, lines 27--29). -/
theorem det_blockExtract_reindex (G : LinearGaussianDAG M K d) {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (eS : β → Fin M) (σ : α ≃ β) :
    (G.blockExtract (eS ∘ σ) (eS ∘ σ)).det = (G.blockExtract eS eS).det := by
  let eIdx : (Σ a : α, Fin (d (eS (σ a)))) ≃ (Σ b : β, Fin (d (eS b))) :=
    Equiv.sigmaCongr σ (fun _ => Equiv.refl _)
  have hsub :
      G.blockExtract (eS ∘ σ) (eS ∘ σ) =
        (G.blockExtract eS eS).submatrix eIdx eIdx := by
    ext u v
    rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- Upper-triangular block index set `{(j, k) | k ≤ j}` computed by one `K`-recursion sweep. -/
def upperTriangularBlockPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter fun p => p.2.val ≤ p.1.val

/-- Exact number `M(M + 1)/2` of upper-triangular covariance blocks computed by `(4)`
(Remark 2 `rem:complexity`). -/
theorem card_upperTriangularBlockPairs (M : ℕ) :
    (upperTriangularBlockPairs M).card = M * (M + 1) / 2 := by
  have hnat : ∀ N : ℕ, 2 * ∑ n ∈ Finset.range N, (n + 1) = N * (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hsum : (upperTriangularBlockPairs M).card =
      ∑ j : Fin M, (Finset.univ.filter fun k : Fin M => k.val ≤ j.val).card := by
    rw [upperTriangularBlockPairs, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]
  have hrow : ∀ j : Fin M,
      (Finset.univ.filter fun k : Fin M => k.val ≤ j.val).card = j.val + 1 := by
    intro j
    rw [← Finset.card_range (j.val + 1)]
    refine Finset.card_nbij' (fun k => k.val)
        (fun n => if hn : n < M then ⟨n, hn⟩ else j) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    · intro n hn
      have hn' : n ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hnM : n < M := lt_of_le_of_lt hn' j.isLt
      simp only [hnM, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hn'
    · intro k _; simp [k.isLt]
    · intro n hn
      have hn' : n ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hnM : n < M := lt_of_le_of_lt hn' j.isLt
      simp [hnM]
  rw [hsum]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun n => n + 1)]
  have hmul := hnat M
  omega

/-- Memory entry count `∑_{k ≤ j} d_j d_k` across all upper-triangular blocks (Remark 2). -/
def kRecMemoryEntries (d : Fin M → ℕ) : ℕ :=
  ∑ p ∈ upperTriangularBlockPairs M, d p.1 * d p.2

/-- Uniform memory bound `kRecMemoryEntries d ≤ M^2 d_max^2` (Remark 2 `rem:complexity`). -/
theorem kRecMemoryEntries_le {dMax : ℕ} (hd : ∀ j : Fin M, d j ≤ dMax) :
    kRecMemoryEntries d ≤ M ^ 2 * dMax ^ 2 := by
  have h1 : kRecMemoryEntries d ≤ (upperTriangularBlockPairs M).card * dMax ^ 2 := by
    unfold kRecMemoryEntries
    calc ∑ p ∈ upperTriangularBlockPairs M, d p.1 * d p.2
        ≤ ∑ _p ∈ upperTriangularBlockPairs M, dMax * dMax :=
          Finset.sum_le_sum fun p _ => Nat.mul_le_mul (hd p.1) (hd p.2)
      _ = (upperTriangularBlockPairs M).card * dMax ^ 2 := by
          simp only [Finset.sum_const, smul_eq_mul, sq]
  have htri : M * (M + 1) / 2 ≤ M ^ 2 := by
    rcases M with _ | m
    · simp
    · exact Nat.div_le_of_le_mul (by nlinarith)
  rw [card_upperTriangularBlockPairs] at h1
  exact h1.trans (Nat.mul_le_mul_right _ htri)

/-- Scalar arithmetic operation count for block `(j, k)` (`k ≤ j`) of `(4)` (Remark 2). -/
def kRecBlockOps (G : LinearGaussianDAG M K d) (j k : Fin M) : ℕ :=
  if j.val < K then 0
  else if k.val < j.val then
    ∑ i ∈ G.parents j, (2 * d j * d i * d k + d j * d k)
  else if k.val = j.val then
    ∑ i ∈ G.parents j, ∑ i' ∈ G.parents j,
      (2 * d j * d i * d i' + 2 * d j * d i' * d j + d j * d j) + d j * d j
  else 0

/-- Total scalar arithmetic operations in one forward `K`-recursion sweep (Remark 2). -/
def kRecTotalOps (G : LinearGaussianDAG M K d) : ℕ :=
  ∑ p ∈ upperTriangularBlockPairs M, G.kRecBlockOps p.1 p.2

/-- Uniform `O(M^2 d_max^3)` arithmetic bound under bounded in-degree `|Pa(j)| ≤ pMax`
and dimension `d_j ≤ dMax` (Remark 2 `rem:complexity`). -/
theorem kRecTotalOps_le (G : LinearGaussianDAG M K d) {dMax pMax : ℕ}
    (hd : ∀ j : Fin M, d j ≤ dMax) (hp : ∀ j : Fin M, (G.parents j).card ≤ pMax) :
    G.kRecTotalOps ≤ M ^ 2 * ((5 * pMax ^ 2 + 1) * dMax ^ 3) := by
  have hsq_le_cube : ∀ a b : ℕ, a ≤ dMax → b ≤ dMax → a * b ≤ dMax ^ 3 := by
    intro a b ha hb
    rcases eq_or_ne dMax 0 with rfl | hne
    · have : a = 0 := Nat.eq_zero_of_le_zero ha; simp [this]
    · have h1 : 1 ≤ dMax := Nat.pos_of_ne_zero hne
      calc a * b ≤ dMax * dMax := Nat.mul_le_mul ha hb
        _ = dMax * dMax * 1 := (mul_one _).symm
        _ ≤ dMax * dMax * dMax := Nat.mul_le_mul_left _ h1
        _ = dMax ^ 3 := by ring
  have htriple : ∀ a b c : ℕ, a ≤ dMax → b ≤ dMax → c ≤ dMax → a * b * c ≤ dMax ^ 3 := by
    intro a b c ha hb hc
    exact (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans_eq (by ring)
  have hblock : ∀ j k : Fin M, G.kRecBlockOps j k ≤ (5 * pMax ^ 2 + 1) * dMax ^ 3 := by
    intro j k
    unfold kRecBlockOps
    split_ifs
    · exact Nat.zero_le _
    · have hp_one : pMax ≤ pMax ^ 2 := Nat.le_self_pow (by decide) pMax
      have hp3 : 3 * pMax ≤ 5 * pMax ^ 2 + 1 := by nlinarith [hp_one]
      calc ∑ i ∈ G.parents j, (2 * d j * d i * d k + d j * d k)
          ≤ ∑ _i ∈ G.parents j, (2 * dMax ^ 3 + dMax ^ 3) := by
            refine Finset.sum_le_sum fun i _ => add_le_add ?_ (hsq_le_cube _ _ (hd j) (hd k))
            rw [mul_assoc, mul_assoc]
            exact Nat.mul_le_mul_left 2 (by
              rw [← mul_assoc]; exact htriple _ _ _ (hd j) (hd i) (hd k))
        _ = (3 * (G.parents j).card) * dMax ^ 3 := by
            simp only [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ (3 * pMax) * dMax ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (hp j))
        _ ≤ (5 * pMax ^ 2 + 1) * dMax ^ 3 :=
            Nat.mul_le_mul_right _ hp3
    · have hinner :
          ∑ i ∈ G.parents j, ∑ i' ∈ G.parents j,
            (2 * d j * d i * d i' + 2 * d j * d i' * d j + d j * d j) ≤
          (G.parents j).card ^ 2 * (5 * dMax ^ 3) := by
        calc ∑ i ∈ G.parents j, ∑ i' ∈ G.parents j,
              (2 * d j * d i * d i' + 2 * d j * d i' * d j + d j * d j)
            ≤ ∑ _i ∈ G.parents j, ∑ _i' ∈ G.parents j,
                (2 * dMax ^ 3 + 2 * dMax ^ 3 + dMax ^ 3) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ =>
                add_le_add (add_le_add ?_ ?_) (hsq_le_cube _ _ (hd j) (hd j))
              · rw [mul_assoc, mul_assoc]
                exact Nat.mul_le_mul_left 2 (by
                  rw [← mul_assoc]; exact htriple _ _ _ (hd j) (hd i) (hd i'))
              · rw [mul_assoc, mul_assoc]
                exact Nat.mul_le_mul_left 2 (by
                  rw [← mul_assoc]; exact htriple _ _ _ (hd j) (hd i') (hd j))
          _ = (G.parents j).card ^ 2 * (5 * dMax ^ 3) := by
            simp only [Finset.sum_const, smul_eq_mul]; ring
      have hp2 : (G.parents j).card ^ 2 ≤ pMax ^ 2 := Nat.pow_le_pow_left (hp j) 2
      calc _ ≤ (G.parents j).card ^ 2 * (5 * dMax ^ 3) + dMax ^ 3 :=
            add_le_add hinner (hsq_le_cube _ _ (hd j) (hd j))
        _ ≤ pMax ^ 2 * (5 * dMax ^ 3) + dMax ^ 3 :=
            add_le_add_left (Nat.mul_le_mul_right _ hp2) _
        _ = (5 * pMax ^ 2 + 1) * dMax ^ 3 := by ring
    · exact Nat.zero_le _
  have h1 :
      G.kRecTotalOps ≤ (upperTriangularBlockPairs M).card * ((5 * pMax ^ 2 + 1) * dMax ^ 3) := by
    unfold kRecTotalOps
    exact (Finset.sum_le_sum fun p _ => hblock p.1 p.2).trans_eq (by
      simp only [Finset.sum_const, smul_eq_mul])
  have htri : M * (M + 1) / 2 ≤ M ^ 2 := by
    rcases M with _ | m
    · simp
    · exact Nat.div_le_of_le_mul (by nlinarith)
  rw [card_upperTriangularBlockPairs] at h1
  exact h1.trans (Nat.mul_le_mul_right _ htri)

end LinearGaussianDAG

/-- Constructs a `LinearGaussianDAG` whose edge matrices evaluate `EdgeFactorChain` factors
(Section II-B1). -/
def LinearGaussianDAG.ofEdgeFactorChains {M K : ℕ} {d : Fin M → ℕ} (hK : K < M)
    (parents : Fin M → Finset (Fin M))
    (parents_root : ∀ {r : Fin M}, r.val < K → parents r = ∅)
    (parents_lt : ∀ {j : Fin M}, K ≤ j.val → ∀ i ∈ parents j, i.val < j.val)
    (rootCov : ∀ (r r' : Fin M), r.val < K → r'.val < K → Matrix (Fin (d r)) (Fin (d r')) ℂ)
    (rootCov_herm : ∀ (r r' : Fin M) (hr : r.val < K) (hr' : r'.val < K),
      (rootCov r r' hr hr')ᴴ = rootCov r' r hr' hr)
    (noiseCov : ∀ (j : Fin M), K ≤ j.val → Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (noiseCov_herm : ∀ (j : Fin M) (hj : K ≤ j.val), (noiseCov j hj).IsHermitian)
    (factors : ∀ (j i : Fin M), EdgeFactorChain (d j) (d i))
    (factors_zero : ∀ {j i : Fin M}, i ∉ parents j → (factors j i).eval = 0) :
    LinearGaussianDAG M K d where
  hK := hK
  parents := parents
  parents_root := parents_root
  parents_lt := parents_lt
  rootCov := rootCov
  rootCov_herm := rootCov_herm
  edgeMat j i := (factors j i).eval
  edgeMat_eq_zero_of_not_mem := factors_zero
  noiseCov := noiseCov
  noiseCov_herm := noiseCov_herm

@[simp]
theorem LinearGaussianDAG.ofEdgeFactorChains_edgeMat {M K : ℕ} {d : Fin M → ℕ}
    (hK : K < M) (parents : Fin M → Finset (Fin M))
    (parents_root : ∀ {r : Fin M}, r.val < K → parents r = ∅)
    (parents_lt : ∀ {j : Fin M}, K ≤ j.val → ∀ i ∈ parents j, i.val < j.val)
    (rootCov : ∀ (r r' : Fin M), r.val < K → r'.val < K → Matrix (Fin (d r)) (Fin (d r')) ℂ)
    (rootCov_herm : ∀ (r r' : Fin M) (hr : r.val < K) (hr' : r'.val < K),
      (rootCov r r' hr hr')ᴴ = rootCov r' r hr' hr)
    (noiseCov : ∀ (j : Fin M), K ≤ j.val → Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (noiseCov_herm : ∀ (j : Fin M) (hj : K ≤ j.val), (noiseCov j hj).IsHermitian)
    (factors : ∀ (j i : Fin M), EdgeFactorChain (d j) (d i))
    (factors_zero : ∀ {j i : Fin M}, i ∉ parents j → (factors j i).eval = 0)
    (j i : Fin M) :
    (LinearGaussianDAG.ofEdgeFactorChains hK parents parents_root parents_lt
      rootCov rootCov_herm noiseCov noiseCov_herm factors factors_zero).edgeMat j i =
      (factors j i).eval := (rfl)

end Papers.arxiv_2606_22301
