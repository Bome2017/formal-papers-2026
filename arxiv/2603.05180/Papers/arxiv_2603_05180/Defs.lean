module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Dimitropoulos, Achilleas
   Michalopoulos, Dimitrios Tsitsigkos, Nikos Mamoulis, "CRISP: Correlation-Resilient Indexing
   via Subspace Partitioning", arXiv:2603.05180, https://arxiv.org/abs/2603.05180. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for CRISP (`arXiv:2603.05180`)

Core mathematical definitions for *CRISP: Correlation-Resilient Indexing via Subspace
Partitioning* (`main.tex`, `arXiv:2603.05180`), covering
Sections 3 and 4.1--4.3:

## Main definitions

- `Papers.arxiv_2603_05180.ExecutionMode`: Dual-mode query execution flag (`guaranteed`,
  `φ = 0`; `optimized`, `φ = 1`, `main.tex:242`, `341`, `452`).
- `Papers.arxiv_2603_05180.IsNearestNeighbor`, `IsUniqueNearestNeighbor`, `IsTopK`: Exact
  Euclidean (`L²`) nearest-neighbor and top-`k` predicates (`main.tex:248-252`).
- `Papers.arxiv_2603_05180.rotateVec`, `rotateDataset`: Orthogonal rotation `x ↦ x · R`
  (`main.tex:275-276`, `321`).
- `Papers.arxiv_2603_05180.binaryQuantize`, `bqHammingDist`: Sign binary quantization and
  Hamming distance via `Mathlib.InformationTheory.Hamming.hammingDist` (`main.tex:282`).
- `Papers.arxiv_2603_05180.partialSqDist`, `adsamplingThreshold`, `adsamplingPrunes`:
  ADSampling partial squared Euclidean distance and pruning condition (Eq. (2),
  `main.tex:290-294`).
- `Papers.arxiv_2603_05180.collisionCount`, `stochasticCollisionCount`, `cellWeight`,
  `candidateSet`: Subspace collision count (Eq. (1), `main.tex:261-263`), rank-based weighting
  function (`main.tex:461-467`), and thresholded candidate set (`main.tex:363`, `535`).
- `Papers.arxiv_2603_05180.sampleMean`, `sampleCovariance`, `cevCutoff`,
  `cumulativeExplainedVariance`, `shouldRotate`: Empirical covariance matrix, top-20%
  Cumulative Explained Variance (CEV), and adaptive rotation decision rule (`main.tex:312-324`).

## Main results

- Semantic API lemmas for nearest-neighbor predicates, orthogonal rotations, binary
  quantization, ADSampling, subspace collision counts, candidate sets, rank weights, and CEV,
  proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_05180

/-! ### Execution Modes -/

/-- Dual-mode execution flag `φ` for CRISP's query engine: Guaranteed Mode (`φ = 0`) performs
binary collision counting and exhaustive exact `L²` verification; Optimized Mode (`φ = 1`) uses
rank-based weighted scoring, Hamming re-ranking, ADSampling, and patience termination
(`main.tex:242`, `341`, `452`). -/
inductive ExecutionMode
  | guaranteed
  | optimized
  deriving DecidableEq, Repr

/-- Numeric flag `φ ∈ {0, 1}` corresponding to an execution mode (`main.tex:454`, `456`). -/
def ExecutionMode.toFlag : ExecutionMode → Fin 2
  | .guaranteed => 0
  | .optimized => 1

@[simp]
theorem ExecutionMode.toFlag_guaranteed : ExecutionMode.guaranteed.toFlag = 0 := by rfl

@[simp]
theorem ExecutionMode.toFlag_optimized : ExecutionMode.optimized.toFlag = 1 := by rfl

/-! ### Exact and Approximate Similarity Search -/

/-- `iStar` is a true Euclidean (`L²`) nearest neighbor of query `q` in dataset `X`
(`main.tex:248-252`). -/
def IsNearestNeighbor {N D : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) (iStar : Fin N) : Prop :=
  ∀ i : Fin N, dist q (X iStar) ≤ dist q (X i)

/-- `iStar` is the unique Euclidean (`L²`) nearest neighbor of query `q` in dataset `X`. -/
def IsUniqueNearestNeighbor {N D : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) (iStar : Fin N) : Prop :=
  ∀ i : Fin N, i ≠ iStar → dist q (X iStar) < dist q (X i)

/-- `S` is a valid exact top-`k` nearest-neighbor set for query `q` in dataset `X`
(`main.tex:252`). -/
def IsTopK {N D : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) (k : ℕ) (S : Finset (Fin N)) : Prop :=
  S.card = k ∧ ∀ i ∈ S, ∀ j : Fin N, j ∉ S → dist q (X i) ≤ dist q (X j)

/-- Characterization of `IsNearestNeighbor`. -/
theorem isNearestNeighbor_iff {N D : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} {iStar : Fin N} :
    IsNearestNeighbor X q iStar ↔ ∀ i : Fin N, dist q (X iStar) ≤ dist q (X i) :=
  Iff.rfl

/-- Characterization of `IsUniqueNearestNeighbor`. -/
theorem isUniqueNearestNeighbor_iff {N D : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} {iStar : Fin N} :
    IsUniqueNearestNeighbor X q iStar ↔ ∀ i : Fin N, i ≠ iStar → dist q (X iStar) < dist q (X i) :=
  Iff.rfl

/-- Characterization of `IsTopK`. -/
theorem isTopK_iff {N D : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} {k : ℕ} {S : Finset (Fin N)} :
    IsTopK X q k S ↔
      S.card = k ∧ ∀ i ∈ S, ∀ j : Fin N, j ∉ S → dist q (X i) ≤ dist q (X j) :=
  Iff.rfl

/-- A unique nearest neighbor is in particular a nearest neighbor. -/
theorem IsUniqueNearestNeighbor.isNearestNeighbor {N D : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)} {iStar : Fin N}
    (h : IsUniqueNearestNeighbor X q iStar) : IsNearestNeighbor X q iStar := by
  intro i
  by_cases hi : i = iStar
  · rw [hi]
  · exact le_of_lt (h i hi)

/-- Any dataset point with distance at most that of a nearest neighbor achieves the exact minimum
distance. -/
theorem IsNearestNeighbor.dist_eq_of_le {N D : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)} {iStar j : Fin N}
    (h : IsNearestNeighbor X q iStar) (hj : dist q (X j) ≤ dist q (X iStar)) :
    dist q (X j) = dist q (X iStar) :=
  le_antisymm hj (h j)

/-- Any dataset point with distance at most that of a unique nearest neighbor must equal it. -/
theorem IsUniqueNearestNeighbor.eq_of_dist_le {N D : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)} {iStar j : Fin N}
    (h : IsUniqueNearestNeighbor X q iStar) (hj : dist q (X j) ≤ dist q (X iStar)) :
    j = iStar := by
  by_contra hne
  exact not_lt_of_ge hj (h j hne)

/-! ### Orthogonal Rotation, Binary Quantization, and ADSampling -/

/-- Right-multiplication of a `D`-dimensional Euclidean vector by an orthogonal matrix `R ∈ O(D)`,
implementing `x ↦ x · R` (`main.tex:275-276`, `321`). -/
noncomputable def rotateVec {D : ℕ} (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (Matrix.vecMul x.ofLp (R : Matrix (Fin D) (Fin D) ℝ))

/-- Entrywise characterization of `rotateVec`. -/
theorem rotateVec_apply {D : ℕ} (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (j : Fin D) :
    rotateVec R x j = ∑ i : Fin D, x i * (R : Matrix (Fin D) (Fin D) ℝ) i j := by
  change Matrix.vecMul x.ofLp (R : Matrix (Fin D) (Fin D) ℝ) j = _
  simp only [Matrix.vecMul, dotProduct]

/-- Dataset transformation `X' = {x · R | x ∈ X}` via an orthogonal matrix `R ∈ O(D)`
(`main.tex:275-276`, `321`). -/
noncomputable def rotateDataset {N D : ℕ} (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) : Fin N → EuclideanSpace ℝ (Fin D) :=
  fun i ↦ rotateVec R (X i)

@[simp]
theorem rotateDataset_apply {N D : ℕ} (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    rotateDataset R X i = rotateVec R (X i) := by rfl

/-- Sign-based Binary Quantization mapping a continuous vector `x ∈ ℝ^D` to a bitstring
`b(x) ∈ {0, 1}^D` (`main.tex:282`). -/
noncomputable def binaryQuantize {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) : Fin D → Bool :=
  fun i ↦ by
    classical
    exact decide (0 ≤ x i)

/-- Coordinate characterization of `binaryQuantize` returning `true`. -/
theorem binaryQuantize_eq_true_iff {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    binaryQuantize x i = true ↔ 0 ≤ x i := by
  classical
  simp [binaryQuantize]

/-- Coordinate characterization of `binaryQuantize` returning `false`. -/
theorem binaryQuantize_eq_false_iff {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    binaryQuantize x i = false ↔ x i < 0 := by
  classical
  simp [binaryQuantize]

/-- Hamming distance `‖b(q) - b(x)‖_H` between binary-quantized vectors, directly reusing
`Mathlib.InformationTheory.Hamming.hammingDist` (`main.tex:282`, `497`). -/
noncomputable def bqHammingDist {D : ℕ}
    (q x : EuclideanSpace ℝ (Fin D)) : ℕ :=
  hammingDist (binaryQuantize q) (binaryQuantize x)

/-- Formula relating `bqHammingDist` to `hammingDist`. -/
theorem bqHammingDist_eq {D : ℕ} (q x : EuclideanSpace ℝ (Fin D)) :
    bqHammingDist q x = hammingDist (binaryQuantize q) (binaryQuantize x) := by rfl

/-- Partial sum of squared coordinate differences `d_t²(q, x) = ∑_{i=1}^t (q_i - x_i)²` used by
ADSampling (`main.tex:290-294`). -/
def partialSqDist {D : ℕ} (t : ℕ) (ht : t ≤ D)
    (q x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i : Fin t, (q (Fin.castLE ht i) - x (Fin.castLE ht i)) ^ 2

/-- Sum representation of `partialSqDist`. -/
theorem partialSqDist_eq_sum {D : ℕ} (t : ℕ) (ht : t ≤ D)
    (q x : EuclideanSpace ℝ (Fin D)) :
    partialSqDist t ht q x = ∑ i : Fin t, (q (Fin.castLE ht i) - x (Fin.castLE ht i)) ^ 2 := by
  rfl

/-- ADSampling relative-error pruning threshold `r_k² · (t / D) · (1 + ε₀ / √t)²`
(Eq. (2), `main.tex:291-293`). -/
noncomputable def adsamplingThreshold (D t : ℕ) (eps0 rkSq : ℝ) : ℝ :=
  rkSq * ((t : ℝ) / (D : ℝ)) * (1 + eps0 / Real.sqrt (t : ℝ)) ^ 2

/-- Explicit formula for `adsamplingThreshold`. -/
theorem adsamplingThreshold_eq (D t : ℕ) (eps0 rkSq : ℝ) :
    adsamplingThreshold D t eps0 rkSq =
      rkSq * ((t : ℝ) / (D : ℝ)) * (1 + eps0 / Real.sqrt (t : ℝ)) ^ 2 := by rfl

/-- ADSampling pruning predicate `d_t²(q, x) > r_k² · (t / D) · (1 + ε₀ / √t)²`
(Eq. (2), `main.tex:291-293`). -/
def adsamplingPrunes {D : ℕ} (t : ℕ) (ht : t ≤ D) (eps0 rkSq : ℝ)
    (q x : EuclideanSpace ℝ (Fin D)) : Prop :=
  adsamplingThreshold D t eps0 rkSq < partialSqDist t ht q x

/-- Characterization of `adsamplingPrunes`. -/
theorem adsamplingPrunes_iff {D : ℕ} (t : ℕ) (ht : t ≤ D) (eps0 rkSq : ℝ)
    (q x : EuclideanSpace ℝ (Fin D)) :
    adsamplingPrunes t ht eps0 rkSq q x ↔
      adsamplingThreshold D t eps0 rkSq < partialSqDist t ht q x :=
  Iff.rfl

/-- Default ADSampling safety margin `ε₀ = 2.1` used in CRISP (`main.tex:294`). -/
noncomputable def defaultADSamplingEps0 : ℝ := 21 / 10

/-- Numerical value of `defaultADSamplingEps0`. -/
theorem defaultADSamplingEps0_eq : defaultADSamplingEps0 = 21 / 10 := by rfl

/-! ### Subspace Collision Counting and Rank-Based Weighting -/

/-- Deterministic subspace collision count `S_col(q, x) = ∑_{m=1}^M 1(u_m(x) ∈ U_m(q))`
(Eq. (1), `main.tex:261-263`). -/
def collisionCount {M : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cellOf : Fin M → Cell) (activated : Fin M → Finset Cell) : ℕ :=
  ∑ m : Fin M, if cellOf m ∈ activated m then 1 else 0

/-- Sum formula for `collisionCount`. -/
theorem collisionCount_eq_sum {M : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cellOf : Fin M → Cell) (activated : Fin M → Finset Cell) :
    collisionCount cellOf activated =
      ∑ m : Fin M, if cellOf m ∈ activated m then 1 else 0 := by rfl

/-- The collision count across `M` subspaces is at most `M` (`main.tex:267`). -/
theorem collisionCount_le {M : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cellOf : Fin M → Cell) (activated : Fin M → Finset Cell) :
    collisionCount cellOf activated ≤ M := by
  calc
    collisionCount cellOf activated
        ≤ ∑ _m : Fin M, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro m _
          split_ifs <;> omega
    _ = M := by simp

/-- Monotonicity of `collisionCount` with respect to activated cell sets. -/
theorem collisionCount_mono {M : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cellOf : Fin M → Cell) {U₁ U₂ : Fin M → Finset Cell}
    (hU : ∀ m, U₁ m ⊆ U₂ m) :
    collisionCount cellOf U₁ ≤ collisionCount cellOf U₂ := by
  apply Finset.sum_le_sum
  intro m _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hU m h1) h2
  · omega
  · exact le_rfl

/-- Real-valued stochastic subspace collision count `S_col(ω) = ∑_{m=1}^M 1_{E_m}(ω)` for
subspace collision events `collide : Fin M → Set Ω` (Eq. (1), `main.tex:261-263`; Section 5,
`main.tex:535-554`). -/
noncomputable def stochasticCollisionCount {Ω : Type*} {M : ℕ}
    (collide : Fin M → Set Ω) (ω : Ω) : ℝ :=
  ∑ m : Fin M, (collide m).indicator (fun _ ↦ (1 : ℝ)) ω

/-- Sum-of-indicators formula for `stochasticCollisionCount`. -/
theorem stochasticCollisionCount_eq_sum {Ω : Type*} {M : ℕ}
    (collide : Fin M → Set Ω) (ω : Ω) :
    stochasticCollisionCount collide ω =
      ∑ m : Fin M, (collide m).indicator (fun _ ↦ (1 : ℝ)) ω := by rfl

/-- Bridge equating `stochasticCollisionCount` on cell-membership events `{ω | u_m(ω) ∈ U_m(ω)}`
to the cast of deterministic `collisionCount`. -/
theorem stochasticCollisionCount_eq_collisionCount {Ω : Type*} {M : ℕ} {Cell : Type*}
    [DecidableEq Cell] (cellOf : Ω → Fin M → Cell) (activated : Ω → Fin M → Finset Cell) (ω : Ω) :
    stochasticCollisionCount (fun m ↦ {ω' | cellOf ω' m ∈ activated ω' m}) ω =
      (collisionCount (cellOf ω) (activated ω) : ℝ) := by
  simp only [stochasticCollisionCount, collisionCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : cellOf ω m ∈ activated ω m
  · simp [Set.indicator_of_mem, h]
  · simp [Set.indicator_of_notMem, h]

/-- `stochasticCollisionCount` is nonnegative. -/
theorem stochasticCollisionCount_nonneg {Ω : Type*} {M : ℕ}
    (collide : Fin M → Set Ω) (ω : Ω) :
    0 ≤ stochasticCollisionCount collide ω := by
  apply Finset.sum_nonneg
  intro m _
  by_cases h : ω ∈ collide m
  · simp [Set.indicator_of_mem, h]
  · simp [Set.indicator_of_notMem, h]

/-- `stochasticCollisionCount` is bounded above by the number of subspaces `M`. -/
theorem stochasticCollisionCount_le {Ω : Type*} {M : ℕ}
    (collide : Fin M → Set Ω) (ω : Ω) :
    stochasticCollisionCount collide ω ≤ (M : ℝ) := by
  calc
    stochasticCollisionCount collide ω
        ≤ ∑ _m : Fin M, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro m _
          by_cases h : ω ∈ collide m
          · simp [Set.indicator_of_mem, h]
          · simp [Set.indicator_of_notMem, h]
    _ = (M : ℝ) := by simp

/-- Rank-based collision weight `W(q^(m), x^(m))`: uniform weight `1` in Guaranteed Mode
(`φ = 0`), and double weight `2` for top-`kSize` visited cells (`rank ≤ kSize`) vs. `1`
otherwise in Optimized Mode (`φ = 1`) (`main.tex:352-355`, `461-467`). -/
def cellWeight (mode : ExecutionMode) (kSize rank : ℕ) : ℕ :=
  match mode with
  | .guaranteed => 1
  | .optimized => if rank ≤ kSize then 2 else 1

@[simp]
theorem cellWeight_guaranteed (kSize rank : ℕ) :
    cellWeight .guaranteed kSize rank = 1 := by rfl

/-- In Optimized Mode, cells visited at rank `≤ kSize` receive double weight `2`. -/
theorem cellWeight_optimized_le (kSize rank : ℕ) (h : rank ≤ kSize) :
    cellWeight .optimized kSize rank = 2 := by
  simp [cellWeight, h]

/-- In Optimized Mode, cells visited after rank `kSize` receive standard weight `1`. -/
theorem cellWeight_optimized_gt (kSize rank : ℕ) (h : kSize < rank) :
    cellWeight .optimized kSize rank = 1 := by
  simp [cellWeight, not_le.mpr h]

/-- Every cell collision weight is at least `1`. -/
theorem one_le_cellWeight (mode : ExecutionMode) (kSize rank : ℕ) :
    1 ≤ cellWeight mode kSize rank := by
  cases mode with
  | guaranteed => simp [cellWeight]
  | optimized =>
    simp only [cellWeight]
    split_ifs <;> omega

/-- Every cell collision weight is at most `2`. -/
theorem cellWeight_le_two (mode : ExecutionMode) (kSize rank : ℕ) :
    cellWeight mode kSize rank ≤ 2 := by
  cases mode with
  | guaranteed => simp [cellWeight]
  | optimized =>
    simp only [cellWeight]
    split_ifs <;> omega

/-- Candidate set `C = {x | score x ≥ τ}` retained after collision-threshold filtering
(`main.tex:363`, `492`, `535`). -/
noncomputable def candidateSet {N : ℕ} (score : Fin N → ℕ) (τ : ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun x ↦ τ ≤ (score x : ℝ)

/-- Membership characterization for `candidateSet`. -/
theorem mem_candidateSet_iff {N : ℕ} (score : Fin N → ℕ) (τ : ℝ) (x : Fin N) :
    x ∈ candidateSet score τ ↔ τ ≤ (score x : ℝ) := by
  classical
  simp [candidateSet]

/-- Higher scores yield a superset of filtered candidates at the same threshold `τ`. -/
theorem candidateSet_mono_score {N : ℕ} {s₁ s₂ : Fin N → ℕ} {τ : ℝ}
    (h : ∀ x, s₁ x ≤ s₂ x) :
    candidateSet s₁ τ ⊆ candidateSet s₂ τ := by
  intro x hx
  rw [mem_candidateSet_iff] at hx ⊢
  exact le_trans hx (Nat.cast_le.mpr (h x))

/-- Raising the collision threshold `τ` shrinks the filtered candidate set. -/
theorem candidateSet_antitone_threshold {N : ℕ} (score : Fin N → ℕ) {τ₁ τ₂ : ℝ}
    (h : τ₁ ≤ τ₂) :
    candidateSet score τ₂ ⊆ candidateSet score τ₁ := by
  intro x hx
  rw [mem_candidateSet_iff] at hx ⊢
  exact le_trans h hx

/-! ### Spectral Correlation Check and Cumulative Explained Variance (CEV) -/

/-- Empirical mean vector `(1 / n) ∑_{i=1}^n x_i` of a finite sample. -/
noncomputable def sampleMean {n D : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, X i

/-- Coordinate formula for `sampleMean`. -/
theorem sampleMean_apply {n D : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin D)) (a : Fin D) :
    sampleMean X a = ((n : ℝ)⁻¹) * ∑ i : Fin n, X i a := by
  simp [sampleMean, Finset.sum_apply]

/-- Empirical covariance matrix `(1 / n) ∑_{i=1}^n (x_i - μ)(x_i - μ)ᵀ` computed on a sample
(`main.tex:314`). -/
noncomputable def sampleCovariance {n D : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun a b ↦
    ((n : ℝ)⁻¹) * ∑ i : Fin n, (X i a - sampleMean X a) * (X i b - sampleMean X b)

/-- Entrywise formula for `sampleCovariance`. -/
theorem sampleCovariance_apply {n D : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin D)) (a b : Fin D) :
    sampleCovariance X a b =
      ((n : ℝ)⁻¹) * ∑ i : Fin n, (X i a - sampleMean X a) * (X i b - sampleMean X b) := by
  simp [sampleCovariance]

/-- Top-20% principal component cutoff `k = ⌊0.2 · D⌋ = D / 5` (`main.tex:317`). -/
def cevCutoff (D : ℕ) : ℕ := D / 5

/-- Arithmetic formula for `cevCutoff`. -/
theorem cevCutoff_eq_div (D : ℕ) : cevCutoff D = D / 5 := by rfl

/-- Cumulative Explained Variance `CEV(S) = (∑_{i < k} λ_i) / (∑_{j=1}^D λ_j)` where
`λ_0 ≥ λ_1 ≥ … ≥ λ_{D-1} ≥ 0` are the sorted eigenvalues of the positive semidefinite
covariance matrix `S` and `k = ⌊0.2 · D⌋` (`main.tex:316-318`). -/
noncomputable def cumulativeExplainedVariance {D : ℕ}
    {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosSemidef) : ℝ :=
  (∑ i : Fin (Fintype.card (Fin D)) with i.val < cevCutoff D,
    hS.isHermitian.eigenvalues₀ i) /
    (∑ j : Fin (Fintype.card (Fin D)), hS.isHermitian.eigenvalues₀ j)

/-- Ratio formula for `cumulativeExplainedVariance`. -/
theorem cumulativeExplainedVariance_eq_div {D : ℕ}
    {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosSemidef) :
    cumulativeExplainedVariance hS =
      (∑ i : Fin (Fintype.card (Fin D)) with i.val < cevCutoff D,
        hS.isHermitian.eigenvalues₀ i) /
        (∑ j : Fin (Fintype.card (Fin D)), hS.isHermitian.eigenvalues₀ j) := by rfl

/-- Default empirical CEV threshold `τ_CEV = 0.85` triggering randomized orthogonal rotation
(`main.tex:320`). -/
noncomputable def defaultCevThreshold : ℝ := 17 / 20

/-- Numerical value of `defaultCevThreshold`. -/
theorem defaultCevThreshold_eq : defaultCevThreshold = 17 / 20 := by rfl

/-- CRISP's adaptive preprocessing decision: apply randomized orthogonal rotation iff
`CEV(S) > τ_CEV` (`main.tex:320-324`). -/
def shouldRotate {D : ℕ} {S : Matrix (Fin D) (Fin D) ℝ}
    (hS : S.PosSemidef) (τCev : ℝ := defaultCevThreshold) : Prop :=
  τCev < cumulativeExplainedVariance hS

/-- Characterization of `shouldRotate`. -/
theorem shouldRotate_iff {D : ℕ} {S : Matrix (Fin D) (Fin D) ℝ}
    (hS : S.PosSemidef) (τCev : ℝ := defaultCevThreshold) :
    shouldRotate hS τCev ↔ τCev < cumulativeExplainedVariance hS :=
  Iff.rfl

end Papers.arxiv_2603_05180

end
