module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuemeng Xu, Zongxi Liu, Junyu Long, Yiming
   Huang, Jiarui Guo, Yangyujia Wang, Jiachen Xu, Dongyuan Yu, Zongwei Lv, Tong Yang,
   "InSituANN: Revisiting IVF for PCIe-Efficient Billion-Scale Vector Search", arXiv:2608.08751,
   https://arxiv.org/abs/2608.08751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Core Definitions for InSituANN (IVF, Product Quantization, and Pipelined Search)

This module defines the mathematical objects underlying InSituANN
(`arXiv:2608.08751`, *InSituANN: Revisiting IVF for PCIe-Efficient Billion-Scale Vector Search*):

- Exact and approximate top-`K` selection predicates (`IsTopK` and `IsMinSumTopK`,
  modeling Equations (1) and (2) in `main.tex:339-358`).
- Inverted file (IVF) indexes (`IVFIndex`), inverted lists, probed candidate pools, and
  cluster-major contiguous offsets (`main.tex:326-364`, `467-473`, `584-590`).
- Batched query-centroid squared L2 distance matrices (`batchSqDistMatrix`, Equation (6) in
  `main.tex:545-550`).
- Orthogonal subspace decomposition (`subvec`, `reassemble`), Product Quantization codebooks
  (`PQCodebook`), Asymmetric Distance Computation (Equations (3)-(5) in `main.tex:375-402`),
  and Residual-PQ lookup tables (`main.tex:616-643`).
- One-batch-deep producer-consumer GPU/CPU pipeline timing (`pipeFinishGPU`, `pipeFinishCPU`,
  `pipelineMakespan`, `serialMakespan`, `main.tex:706-733`).
-/

namespace Papers.arxiv_2608_08751

public section

/-! ### Top-K Selection Predicates (Equations (1)-(2)) -/

/-- A subset `S ⊆ U` of cardinality `K` satisfies threshold-dominance top-`K` optimality for score
function `f` if every selected element has score at most every unselected element of `U`. -/
def IsTopK {α : Type*} (U : Finset α) (f : α → ℝ) (K : ℕ) (S : Finset α) : Prop :=
  S ⊆ U ∧ S.card = K ∧ ∀ x ∈ S, ∀ y ∈ U, y ∉ S → f x ≤ f y

/-- Characterization of `IsTopK` by inclusion, cardinality, and threshold dominance. -/
theorem isTopK_iff {α : Type*} {U : Finset α} {f : α → ℝ} {K : ℕ} {S : Finset α} :
    IsTopK U f K S ↔ S ⊆ U ∧ S.card = K ∧ ∀ x ∈ S, ∀ y ∈ U, y ∉ S → f x ≤ f y :=
  Iff.rfl

/-- Inclusion extracted from `IsTopK`. -/
theorem IsTopK.subset {α : Type*} {U : Finset α} {f : α → ℝ} {K : ℕ} {S : Finset α}
    (h : IsTopK U f K S) : S ⊆ U :=
  h.1

/-- Cardinality extracted from `IsTopK`. -/
theorem IsTopK.card_eq {α : Type*} {U : Finset α} {f : α → ℝ} {K : ℕ} {S : Finset α}
    (h : IsTopK U f K S) : S.card = K :=
  h.2.1

/-- Threshold dominance extracted from `IsTopK`. -/
theorem IsTopK.le_of_notMem {α : Type*} {U : Finset α} {f : α → ℝ} {K : ℕ} {S : Finset α}
    (h : IsTopK U f K S) {x y : α} (hx : x ∈ S) (hyU : y ∈ U) (hyS : y ∉ S) : f x ≤ f y :=
  h.2.2 x hx y hyU hyS

/-- A subset `S ⊆ U` of cardinality `K` minimizes the sum `∑ x ∈ S, f x` over all cardinality-`K`
subsets of `U`, matching Equations (1) and (2) (`main.tex:339-358`). -/
def IsMinSumTopK {α : Type*} (U : Finset α) (f : α → ℝ) (K : ℕ) (S : Finset α) : Prop :=
  S ⊆ U ∧ S.card = K ∧ ∀ T : Finset α, T ⊆ U → T.card = K → ∑ x ∈ S, f x ≤ ∑ x ∈ T, f x

/-- Characterization of `IsMinSumTopK` by inclusion, cardinality, and sum minimality. -/
theorem isMinSumTopK_iff {α : Type*} {U : Finset α} {f : α → ℝ} {K : ℕ} {S : Finset α} :
    IsMinSumTopK U f K S ↔
      S ⊆ U ∧ S.card = K ∧ ∀ T : Finset α, T ⊆ U → T.card = K → ∑ x ∈ S, f x ≤ ∑ x ∈ T, f x :=
  Iff.rfl

/-- Inclusion extracted from `IsMinSumTopK`. -/
theorem IsMinSumTopK.subset {α : Type*} {U : Finset α} {f : α → ℝ} {K : ℕ} {S : Finset α}
    (h : IsMinSumTopK U f K S) : S ⊆ U :=
  h.1

/-- Cardinality extracted from `IsMinSumTopK`. -/
theorem IsMinSumTopK.card_eq {α : Type*} {U : Finset α} {f : α → ℝ} {K : ℕ} {S : Finset α}
    (h : IsMinSumTopK U f K S) : S.card = K :=
  h.2.1

/-- Sum minimality extracted from `IsMinSumTopK`. -/
theorem IsMinSumTopK.sum_le {α : Type*} {U : Finset α} {f : α → ℝ} {K : ℕ} {S T : Finset α}
    (h : IsMinSumTopK U f K S) (hTU : T ⊆ U) (hTK : T.card = K) :
    ∑ x ∈ S, f x ≤ ∑ x ∈ T, f x :=
  h.2.2 T hTU hTK

/-- Any two `IsMinSumTopK` solutions on the same pool achieve the same optimal objective sum. -/
theorem IsMinSumTopK.sum_eq {α : Type*} {U : Finset α} {f : α → ℝ} {K : ℕ} {S₁ S₂ : Finset α}
    (h₁ : IsMinSumTopK U f K S₁) (h₂ : IsMinSumTopK U f K S₂) :
    ∑ x ∈ S₁, f x = ∑ x ∈ S₂, f x :=
  le_antisymm (h₁.sum_le h₂.subset h₂.card_eq) (h₂.sum_le h₁.subset h₁.card_eq)

/-! ### Inverted File (IVF) Index Structure (§2.1, §3.1, §4.2) -/

/-- An Inverted File (IVF) index partitioning `n` database points in a pseudometric space `X`
among `m` centroids, with each database point assigned to a nearest centroid (`main.tex:326-334`).
-/
@[ext]
structure IVFIndex (X : Type*) [PseudoMetricSpace X] (n m : ℕ) where
  /-- Base database vectors `x₁, ..., x_N`. -/
  db : Fin n → X
  /-- Coarse IVF centroids `c₁, ..., c_{N_list}`. -/
  centroids : Fin m → X
  /-- Cluster assignment mapping each database index to its assigned centroid index. -/
  assign : Fin n → Fin m
  /-- Each database point is assigned to a nearest centroid. -/
  assign_optimal :
    ∀ k : Fin n, ∀ j : Fin m, dist (db k) (centroids (assign k)) ≤ dist (db k) (centroids j)

namespace IVFIndex

variable {X : Type*} [PseudoMetricSpace X] {n m : ℕ}

/-- The inverted list `L_i` of database indices assigned to centroid `i` (`main.tex:330-332`). -/
def list (idx : IVFIndex X n m) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ idx.assign k = i

/-- Membership in an inverted list `L_i`. -/
@[simp]
theorem mem_list_iff (idx : IVFIndex X n m) (i : Fin m) (k : Fin n) :
    k ∈ idx.list i ↔ idx.assign k = i := by
  simp [list]

/-- The union of inverted lists selected by a coarse probe set `probed` (`main.tex:354`). -/
def probedPool (idx : IVFIndex X n m) (probed : Finset (Fin m)) : Finset (Fin n) :=
  probed.biUnion idx.list

/-- `probedPool` equals the disjoint union `probed.biUnion idx.list`. -/
theorem probedPool_eq_biUnion (idx : IVFIndex X n m) (probed : Finset (Fin m)) :
    idx.probedPool probed = probed.biUnion idx.list := by
  rfl

/-- Membership in the probed candidate pool `⋃_{i ∈ I_q} L_i`. -/
@[simp]
theorem mem_probedPool_iff (idx : IVFIndex X n m) (probed : Finset (Fin m)) (k : Fin n) :
    k ∈ idx.probedPool probed ↔ idx.assign k ∈ probed := by
  simp [probedPool]

/-- Probing more clusters monotonically expands the candidate pool. -/
@[gcongr]
theorem probedPool_mono (idx : IVFIndex X n m) {I₁ I₂ : Finset (Fin m)} (h : I₁ ⊆ I₂) :
    idx.probedPool I₁ ⊆ idx.probedPool I₂ := by
  intro k hk
  rw [mem_probedPool_iff] at hk ⊢
  exact h hk

/-- Starting offset of inverted list `i` in cluster-major contiguous host storage
(`main.tex:469-473`, `584-590`). -/
def listOffset (idx : IVFIndex X n m) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i), (idx.list j).card

/-- Formula for `listOffset` as a prefix sum of list cardinalities. -/
theorem listOffset_eq_sum (idx : IVFIndex X n m) (i : Fin m) :
    idx.listOffset i = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i), (idx.list j).card := by
  rfl

/-- Coarse search (Equation (1), `main.tex:339-343`): `probed` selects `P` centroids minimizing
total query-centroid distance. -/
def IsCoarseProbe (idx : IVFIndex X n m) (q : X) (P : ℕ) (probed : Finset (Fin m)) : Prop :=
  IsMinSumTopK Finset.univ (fun i ↦ dist q (idx.centroids i)) P probed

/-- Characterization of `IsCoarseProbe`. -/
theorem isCoarseProbe_iff (idx : IVFIndex X n m) (q : X) (P : ℕ) (probed : Finset (Fin m)) :
    idx.IsCoarseProbe q P probed ↔
      IsMinSumTopK Finset.univ (fun i ↦ dist q (idx.centroids i)) P probed :=
  Iff.rfl

/-- Fine search (Equation (2), `main.tex:350-358`): `res` selects `K` vectors from the probed
lists minimizing total exact distance to query `q`. -/
def IsFineResult (idx : IVFIndex X n m) (q : X) (probed : Finset (Fin m)) (K : ℕ)
    (res : Finset (Fin n)) : Prop :=
  IsMinSumTopK (idx.probedPool probed) (fun k ↦ dist q (idx.db k)) K res

/-- Characterization of `IsFineResult`. -/
theorem isFineResult_iff (idx : IVFIndex X n m) (q : X) (probed : Finset (Fin m)) (K : ℕ)
    (res : Finset (Fin n)) :
    idx.IsFineResult q probed K res ↔
      IsMinSumTopK (idx.probedPool probed) (fun k ↦ dist q (idx.db k)) K res :=
  Iff.rfl

/-- Exact `K`-nearest neighbor result over the full database (`main.tex:318-321`). -/
def IsExactKNN (idx : IVFIndex X n m) (q : X) (K : ℕ) (res : Finset (Fin n)) : Prop :=
  IsMinSumTopK Finset.univ (fun k ↦ dist q (idx.db k)) K res

/-- Characterization of `IsExactKNN`. -/
theorem isExactKNN_iff (idx : IVFIndex X n m) (q : X) (K : ℕ) (res : Finset (Fin n)) :
    idx.IsExactKNN q K res ↔ IsMinSumTopK Finset.univ (fun k ↦ dist q (idx.db k)) K res :=
  Iff.rfl

/-- InSituANN-PQ two-stage fine search (`main.tex:404-407`, `528-533`, `641-643`): GPU pruning
selects a bounded rerank candidate set `rerank ⊆ probedPool probed` of cardinality at most
`nRerank`, and CPU verification computes exact top-`K` ranking over `rerank`. -/
def IsPQRerankResult (idx : IVFIndex X n m) (q : X) (probed : Finset (Fin m)) (nRerank K : ℕ)
    (rerank res : Finset (Fin n)) : Prop :=
  rerank ⊆ idx.probedPool probed ∧ rerank.card ≤ nRerank ∧
    IsMinSumTopK rerank (fun k ↦ dist q (idx.db k)) K res

/-- Characterization of `IsPQRerankResult`. -/
theorem isPQRerankResult_iff (idx : IVFIndex X n m) (q : X) (probed : Finset (Fin m))
    (nRerank K : ℕ) (rerank res : Finset (Fin n)) :
    idx.IsPQRerankResult q probed nRerank K rerank res ↔
      rerank ⊆ idx.probedPool probed ∧ rerank.card ≤ nRerank ∧
        IsMinSumTopK rerank (fun k ↦ dist q (idx.db k)) K res :=
  Iff.rfl

end IVFIndex

/-! ### Batched Query-Centroid Squared Distance Matrix (§4.1 Equation (6)) -/

/-- The `B × m` matrix of squared Euclidean distances `‖Q_b - C_i‖₂²` between a batch of `B`
queries and `m` centroids (`main.tex:545-550`). -/
noncomputable def batchSqDistMatrix {B m d : ℕ} (queries : Fin B → EuclideanSpace ℝ (Fin d))
    (centroids : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin B) (Fin m) ℝ :=
  Matrix.of fun b i ↦ ‖queries b - centroids i‖ ^ 2

/-- Entry formula for `batchSqDistMatrix`. -/
theorem batchSqDistMatrix_apply {B m d : ℕ} (queries : Fin B → EuclideanSpace ℝ (Fin d))
    (centroids : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin B) (i : Fin m) :
    batchSqDistMatrix queries centroids b i = ‖queries b - centroids i‖ ^ 2 := by
  rfl

/-- Row matrix `Q ∈ ℝ^{B × d}` whose `b`-th row holds the coordinates of `queries b`. -/
def rowMatrix {B d : ℕ} (vecs : Fin B → EuclideanSpace ℝ (Fin d)) : Matrix (Fin B) (Fin d) ℝ :=
  Matrix.of fun b j ↦ vecs b j

/-- Entry formula for `rowMatrix`. -/
theorem rowMatrix_apply {B d : ℕ} (vecs : Fin B → EuclideanSpace ℝ (Fin d)) (b : Fin B)
    (j : Fin d) : rowMatrix vecs b j = vecs b j := by
  rfl

/-! ### Subspace Decomposition, Product Quantization, and Residual-PQ (§2.2, §4.3) -/

/-- Extract the `m`-th `s`-dimensional sub-vector `x^{(m)}` of `x ∈ ℝ^{M * s}`
(`main.tex:375-378`). -/
def subvec {M s : ℕ} (x : EuclideanSpace ℝ (Fin (M * s))) (m : Fin M) :
    EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 fun j : Fin s ↦ x (finProdFinEquiv (m, j))

/-- Coordinate formula for `subvec`. -/
theorem subvec_apply {M s : ℕ} (x : EuclideanSpace ℝ (Fin (M * s))) (m : Fin M) (j : Fin s) :
    subvec x m j = x (finProdFinEquiv (m, j)) := by
  rfl

/-- Reassemble `M` sub-vectors in `ℝ^s` into a full vector in `ℝ^{M * s}`. -/
def reassemble {M s : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin s)) :
    EuclideanSpace ℝ (Fin (M * s)) :=
  WithLp.toLp 2 fun p : Fin (M * s) ↦
    v (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Coordinate formula for `reassemble` at a product index `(m, j)`. -/
theorem reassemble_apply_prod {M s : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin s)) (m : Fin M)
    (j : Fin s) : reassemble v (finProdFinEquiv (m, j)) = v m j := by
  change v (finProdFinEquiv.symm (finProdFinEquiv (m, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (m, j))).2 = v m j
  rw [Equiv.symm_apply_apply]

/-- Extracting the `m`-th sub-vector of a reassembled vector recovers `v m`. -/
@[simp]
theorem subvec_reassemble {M s : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin s)) (m : Fin M) :
    subvec (reassemble v) m = v m := by
  ext j
  rw [subvec_apply, reassemble_apply_prod]

/-- Reassembling all sub-vectors recovers the original vector. -/
@[simp]
theorem reassemble_subvec {M s : ℕ} (x : EuclideanSpace ℝ (Fin (M * s))) :
    reassemble (subvec x) = x := by
  ext p
  change x (finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2)) = x p
  rw [Prod.mk.eta, Equiv.apply_symm_apply]

/-- Sub-vector extraction preserves zero. -/
@[simp]
theorem subvec_zero {M s : ℕ} (m : Fin M) : subvec (0 : EuclideanSpace ℝ (Fin (M * s))) m = 0 := by
  ext j
  simp [subvec_apply]

/-- Sub-vector extraction distributes over addition. -/
@[simp]
theorem subvec_add {M s : ℕ} (x y : EuclideanSpace ℝ (Fin (M * s))) (m : Fin M) :
    subvec (x + y) m = subvec x m + subvec y m := by
  ext j
  simp [subvec_apply]

/-- Sub-vector extraction distributes over subtraction. -/
@[simp]
theorem subvec_sub {M s : ℕ} (x y : EuclideanSpace ℝ (Fin (M * s))) (m : Fin M) :
    subvec (x - y) m = subvec x m - subvec y m := by
  ext j
  simp [subvec_apply]

/-- Product Quantization codebook storing `K` codewords in `ℝ^s` for each of `M` disjoint
subspaces (`main.tex:375-386`). -/
@[ext]
structure PQCodebook (M s K : ℕ) where
  /-- Codeword `c^{(m)}_j ∈ ℝ^s` for subspace `m` and code index `j`. -/
  codeword : Fin M → Fin K → EuclideanSpace ℝ (Fin s)

namespace PQCodebook

variable {M s K : ℕ}

/-- Decode a PQ code `(i₁, ..., i_M)` to its reconstructed vector in `ℝ^{M * s}`. -/
def decode (cb : PQCodebook M s K) (code : Fin M → Fin K) : EuclideanSpace ℝ (Fin (M * s)) :=
  reassemble fun m ↦ cb.codeword m (code m)

/-- The `m`-th sub-vector of `cb.decode code` is `cb.codeword m (code m)`. -/
@[simp]
theorem subvec_decode (cb : PQCodebook M s K) (code : Fin M → Fin K) (m : Fin M) :
    subvec (cb.decode code) m = cb.codeword m (code m) := by
  exact subvec_reassemble (fun m ↦ cb.codeword m (code m)) m

/-- Optimal PQ encoding predicate (Equation (3), `main.tex:382-386`): each subspace `m` is
quantized to a nearest codeword in `cb.codeword m` under squared L2 distance. -/
def IsPQCode (cb : PQCodebook M s K) (x : EuclideanSpace ℝ (Fin (M * s)))
    (code : Fin M → Fin K) : Prop :=
  ∀ m : Fin M, ∀ j : Fin K,
    ‖subvec x m - cb.codeword m (code m)‖ ^ 2 ≤ ‖subvec x m - cb.codeword m j‖ ^ 2

/-- Characterization of `IsPQCode`. -/
theorem isPQCode_iff (cb : PQCodebook M s K) (x : EuclideanSpace ℝ (Fin (M * s)))
    (code : Fin M → Fin K) :
    cb.IsPQCode x code ↔
      ∀ m : Fin M, ∀ j : Fin K,
        ‖subvec x m - cb.codeword m (code m)‖ ^ 2 ≤ ‖subvec x m - cb.codeword m j‖ ^ 2 :=
  Iff.rfl

/-- Asymmetric Distance Computation (ADC) lookup table (Equation (4), `main.tex:393-396`) for
squared L2 distance: `LUT[m, j] = ‖q^{(m)} - c^{(m)}_j‖₂²`. -/
noncomputable def adcLUT (cb : PQCodebook M s K) (q : EuclideanSpace ℝ (Fin (M * s))) (m : Fin M)
    (j : Fin K) : ℝ :=
  ‖subvec q m - cb.codeword m j‖ ^ 2

/-- Formula for an ADC lookup table entry. -/
theorem adcLUT_apply (cb : PQCodebook M s K) (q : EuclideanSpace ℝ (Fin (M * s))) (m : Fin M)
    (j : Fin K) : cb.adcLUT q m j = ‖subvec q m - cb.codeword m j‖ ^ 2 := by
  rfl

/-- ADC distance estimate (Equation (5), `main.tex:399-402`): sum of subspace LUT entries indexed
by the PQ code. -/
noncomputable def adcDist (cb : PQCodebook M s K) (q : EuclideanSpace ℝ (Fin (M * s)))
    (code : Fin M → Fin K) : ℝ :=
  ∑ m : Fin M, cb.adcLUT q m (code m)

/-- Summation formula for `adcDist`. -/
theorem adcDist_eq_sum (cb : PQCodebook M s K) (q : EuclideanSpace ℝ (Fin (M * s)))
    (code : Fin M → Fin K) : cb.adcDist q code = ∑ m : Fin M, cb.adcLUT q m (code m) := by
  rfl

/-- ADC distance estimates are nonnegative. -/
theorem adcDist_nonneg (cb : PQCodebook M s K) (q : EuclideanSpace ℝ (Fin (M * s)))
    (code : Fin M → Fin K) : 0 ≤ cb.adcDist q code := by
  rw [adcDist_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Residual-PQ lookup table (`main.tex:630-635`): `LUT_m[j] = ‖(q - c)^{(m)} - p_m[j]‖₂²`. -/
noncomputable def residualLUT (cb : PQCodebook M s K) (q c : EuclideanSpace ℝ (Fin (M * s)))
    (m : Fin M) (j : Fin K) : ℝ :=
  cb.adcLUT (q - c) m j

/-- Residual-PQ LUT reduces to the standard ADC LUT on the query residual `q - c`. -/
@[simp]
theorem residualLUT_eq_adcLUT (cb : PQCodebook M s K) (q c : EuclideanSpace ℝ (Fin (M * s)))
    (m : Fin M) (j : Fin K) : cb.residualLUT q c m j = cb.adcLUT (q - c) m j := by
  rfl

/-- Residual-PQ approximate squared distance (`main.tex:636-640`):
`d̃(q, x) = ∑_m LUT_m[a_m(x)]`. -/
noncomputable def residualADCDist (cb : PQCodebook M s K) (q c : EuclideanSpace ℝ (Fin (M * s)))
    (code : Fin M → Fin K) : ℝ :=
  ∑ m : Fin M, cb.residualLUT q c m (code m)

/-- Residual-PQ approximate distance equals `adcDist` evaluated on the query residual `q - c`. -/
@[simp]
theorem residualADCDist_eq_adcDist (cb : PQCodebook M s K)
    (q c : EuclideanSpace ℝ (Fin (M * s))) (code : Fin M → Fin K) :
    cb.residualADCDist q c code = cb.adcDist (q - c) code := by
  rfl

/-- Reconstructed vector `c + r̂` from coarse centroid `c` and residual PQ code `code`. -/
def decodeResidual (cb : PQCodebook M s K) (c : EuclideanSpace ℝ (Fin (M * s)))
    (code : Fin M → Fin K) : EuclideanSpace ℝ (Fin (M * s)) :=
  c + cb.decode code

/-- Formula for `decodeResidual`. -/
theorem decodeResidual_eq (cb : PQCodebook M s K) (c : EuclideanSpace ℝ (Fin (M * s)))
    (code : Fin M → Fin K) : cb.decodeResidual c code = c + cb.decode code := by
  rfl

end PQCodebook

/-! ### One-Batch-Deep Producer-Consumer Pipeline Timing (§4.5) -/

/-- Serial makespan over `n` batches with GPU stage times `g` and CPU stage times `c`
(`main.tex:709-715`). -/
def serialMakespan (g c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (g i + c i)

/-- Summation formula for `serialMakespan`. -/
theorem serialMakespan_eq_sum (g c : ℕ → ℝ) (n : ℕ) :
    serialMakespan g c n = ∑ i ∈ Finset.range n, (g i + c i) := by
  rfl

/-- Serial makespan of zero batches is zero. -/
@[simp]
theorem serialMakespan_zero (g c : ℕ → ℝ) : serialMakespan g c 0 = 0 := by
  exact Finset.sum_range_zero _

/-- Inductive step for `serialMakespan`. -/
@[simp]
theorem serialMakespan_succ (g c : ℕ → ℝ) (n : ℕ) :
    serialMakespan g c (n + 1) = serialMakespan g c n + (g n + c n) := by
  exact Finset.sum_range_succ _ _

private def pipeWindow (g c : ℕ → ℝ) : ℕ → (ℝ × ℝ) × (ℝ × ℝ)
  | 0 =>
    let g0 := g 0
    let c0 := g0 + c 0
    let g1 := g0 + g 1
    let c1 := max g1 c0 + c 1
    ((g0, c0), (g1, c1))
  | k + 1 =>
    let prev := pipeWindow g c k
    let cPrev := prev.1.2
    let gCur := prev.2.1
    let cCur := prev.2.2
    let gNext := max gCur cPrev + g (k + 2)
    let cNext := max gNext cCur + c (k + 2)
    ((gCur, cCur), (gNext, cNext))

/-- GPU completion time of batch `k` in InSituANN's one-batch-deep producer-consumer pipeline
(`main.tex:716-721`): batch `0` finishes at `g 0`, batch `1` starts immediately after batch `0`
hands off (`g 0 + g 1`), and batch `k + 2` starts once GPU completes batch `k + 1` and CPU
frees the one-batch handoff buffer by completing batch `k`. -/
def pipeFinishGPU (g c : ℕ → ℝ) (k : ℕ) : ℝ :=
  (pipeWindow g c k).1.1

/-- CPU completion time of batch `k` in InSituANN's one-batch-deep producer-consumer pipeline
(`main.tex:716-721`). -/
def pipeFinishCPU (g c : ℕ → ℝ) (k : ℕ) : ℝ :=
  (pipeWindow g c k).1.2

/-- GPU completion time for batch `0`. -/
@[simp]
theorem pipeFinishGPU_zero (g c : ℕ → ℝ) : pipeFinishGPU g c 0 = g 0 := by
  rfl

/-- CPU completion time for batch `0`. -/
@[simp]
theorem pipeFinishCPU_zero (g c : ℕ → ℝ) : pipeFinishCPU g c 0 = g 0 + c 0 := by
  rfl

/-- GPU completion time for batch `1`. -/
@[simp]
theorem pipeFinishGPU_one (g c : ℕ → ℝ) : pipeFinishGPU g c 1 = g 0 + g 1 := by
  rfl

/-- GPU completion time recurrence for batch `k + 2` under one-batch-deep backpressure. -/
@[simp]
theorem pipeFinishGPU_add_two (g c : ℕ → ℝ) (k : ℕ) :
    pipeFinishGPU g c (k + 2) =
      max (pipeFinishGPU g c (k + 1)) (pipeFinishCPU g c k) + g (k + 2) := by
  rfl

/-- CPU completion time recurrence for batch `k + 1`. -/
@[simp]
theorem pipeFinishCPU_succ (g c : ℕ → ℝ) : ∀ k : ℕ,
    pipeFinishCPU g c (k + 1) = max (pipeFinishGPU g c (k + 1)) (pipeFinishCPU g c k) + c (k + 1)
  | 0 => by rfl
  | _ + 1 => by rfl

/-- Total pipelined makespan for `n` batches in the one-batch-deep producer-consumer pipeline. -/
def pipelineMakespan (g c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => pipeFinishCPU g c n

/-- Pipelined makespan of zero batches is zero. -/
@[simp]
theorem pipelineMakespan_zero (g c : ℕ → ℝ) : pipelineMakespan g c 0 = 0 := by
  rfl

/-- Pipelined makespan of `n + 1` batches is the CPU completion time of batch `n`. -/
@[simp]
theorem pipelineMakespan_succ (g c : ℕ → ℝ) (n : ℕ) :
    pipelineMakespan g c (n + 1) = pipeFinishCPU g c n := by
  rfl

end

end Papers.arxiv_2608_08751
