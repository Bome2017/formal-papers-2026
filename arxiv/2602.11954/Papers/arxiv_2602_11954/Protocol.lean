module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilhem Repetto, Nojan Sheybani, Gabrielle
   De Micheli, Farinaz Koushanfar, "PAC to the Future: Zero-Knowledge Proofs of PAC Private
   Systems", arXiv:2602.11954, https://arxiv.org/abs/2602.11954. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.Commitment.Defs
public import Cslib.Crypto.Protocols.Commitment.Scheme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2602_11954.Cholesky
public import Papers.arxiv_2602_11954.NoiseGeneration
public import Papers.arxiv_2602_11954.PACPrivacy
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Verifiable PAC-Private Protocol and Zero-Knowledge Mechanisms (Sections 4.2 & 5.3)

Formalization of the two-stage deterministic verifiable PAC-private flow (`algo:general`,
`algo:pac`, `main.tex:507-629`) using `Cslib.Crypto.Protocols.Commitment.Scheme`, together with
the deterministic zero-knowledge mechanisms from Section 5.3 (`main.tex:803-957`):

- Section 4.2 (`algo:general`, `algo:pac`): hash-committed covariance matrix `f_h` and
  deterministic Cholesky noise application `f_PAC`, with completeness, binding under collision
  resistance, distributional soundness, and the end-to-end verifiable PAC privacy theorem.
- Section 5.3.1 (`sec:risco_zero_k_means`, `main.tex:818-846`): fixed-size masked cluster arrays
  `MaskedGroup` and deterministic fixed-iteration ZK $K$-means.
- Section 5.3.1 (`main.tex:832-854`): SVM hyperplane scale invariance, unit normalization,
  reference-vector sign alignment, acute-cone pairwise nonnegativity, and the 3-vector obstruction
  showing arbitrary unit vectors in `ℝ²` cannot always be made pairwise nonnegative by sign flips.
- Section 5.3.2 (`sec:risc_zero_database`, `main.tex:873-957`): recursive filter language
  (`eq:recur`), statistical query mechanism `M_T`, fixed-size `Formula` range semantics, faithful
  compilation `DbFormula.toFilter`, and exact evaluation on the worked database example.
- Intended-domain non-vacuity witnesses on concrete non-degenerate objects (`n = 2`, non-diagonal
  positive-definite matrix, and concrete `Fin 4` PAC-private mechanism).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped Matrix ENNReal RealInnerProductSpace

namespace Papers.arxiv_2602_11954

section TwoStageProtocol

/-- Deterministic hash commitment scheme for a `d × d` real covariance matrix (`main.tex:513`,
`algo:general`, `algo:pac`), built directly on `Cslib.Crypto.Protocols.Commitment.Scheme.ofPure`.
-/
noncomputable def covarianceCommitmentScheme {d : ℕ} {Digest : Type*} [DecidableEq Digest]
    (h : Matrix (Fin d) (Fin d) ℝ → Digest) :
    Cslib.Crypto.Protocols.Commitment.Scheme (Matrix (Fin d) (Fin d) ℝ) Digest Unit :=
  Cslib.Crypto.Protocols.Commitment.Scheme.ofPure
    (fun S ↦ (h S, ()))
    (fun S c _ ↦ decide (h S = c))
    (fun _ ↦ by simp)

/-- The covariance commitment scheme accepts `(S, c, ())` iff `h S = c`. -/
theorem covarianceCommitmentScheme_accepts_iff {d : ℕ} {Digest : Type*} [DecidableEq Digest]
    (h : Matrix (Fin d) (Fin d) ℝ → Digest) (S : Matrix (Fin d) (Fin d) ℝ) (c : Digest) :
    (covarianceCommitmentScheme h).Accepts S c () ↔ h S = c :=
  decide_eq_true_iff

/-- An injective (collision-free) hash function induces a `PerfectlyBinding` commitment scheme
(`main.tex:513`). -/
theorem covarianceCommitmentScheme_perfectlyBinding_of_injective {d : ℕ} {Digest : Type*}
    [DecidableEq Digest] {h : Matrix (Fin d) (Fin d) ℝ → Digest} (hh : Function.Injective h) :
    (covarianceCommitmentScheme h).PerfectlyBinding := by
  intro c S₀ o₀ S₁ o₁ h₀ h₁
  have h₀' : h S₀ = c := (covarianceCommitmentScheme_accepts_iff h S₀ c).mp h₀
  have h₁' : h S₁ = c := (covarianceCommitmentScheme_accepts_iff h S₁ c).mp h₁
  exact hh (h₀'.trans h₁'.symm)

/-- **Algorithm 1 (`algo:general`, `main.tex:566-595`)**: computes the covariance matrix via
Algorithm 3 and returns its public hash digest `h(S)`. -/
noncomputable def algoGeneralDigest {d m : ℕ} {Digest : Type*}
    (h : Matrix (Fin d) (Fin d) ℝ → Digest)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) : Digest :=
  h (algoFhCovariance y A β)

/-- **Algorithm 2 (`algo:pac`, `main.tex:597-629`)**: deterministic evaluation `f_PAC` asserting
`h' = h(S)` and outputting `M(x) + A_chol s` where `A_chol` is the Cholesky factor of `S`. -/
noncomputable def algoPacEval {X Digest : Type*} [DecidableEq Digest] {d : ℕ}
    (M : X → EuclideanSpace ℝ (Fin d)) (h : Matrix (Fin d) (Fin d) ℝ → Digest)
    (h' : Digest) (x : X) (s : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) : Option (EuclideanSpace ℝ (Fin d)) :=
  if h S = h' then some (M x + (choleskyFactor hS).toEuclideanLin s) else none

/-- Completeness of Algorithm 2 (`main.tex:615-616`): when `h' = h S`, `algoPacEval` succeeds and
outputs `M(x) + A_chol s`. -/
theorem algoPacEval_complete {X Digest : Type*} [DecidableEq Digest] {d : ℕ}
    (M : X → EuclideanSpace ℝ (Fin d)) (h : Matrix (Fin d) (Fin d) ℝ → Digest)
    (x : X) (s : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    algoPacEval M h (h S) x s hS = some (M x + (choleskyFactor hS).toEuclideanLin s) := by
  simp [algoPacEval]

/-- Binding / computational integrity of the two-stage protocol (`algo:general` + `algo:pac`,
`main.tex:513, 615`): if the hash commitment scheme is perfectly binding (e.g., `h` is collision-
free) and Stage 2 accepts covariance `S₂` against Stage 1's digest `h S₁`, then `S₂ = S₁` and
the output matches the committed covariance `S₁`. -/
theorem algoPacEval_binding {X Digest : Type*} [DecidableEq Digest] {d : ℕ}
    (M : X → EuclideanSpace ℝ (Fin d)) {h : Matrix (Fin d) (Fin d) ℝ → Digest}
    (hbind : (covarianceCommitmentScheme h).PerfectlyBinding)
    (x : X) (s : EuclideanSpace ℝ (Fin d))
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {out : EuclideanSpace ℝ (Fin d)}
    (hacc : algoPacEval M h (h S₁) x s hS₂ = some out) :
    S₂ = S₁ ∧ out = M x + (choleskyFactor hS₁).toEuclideanLin s := by
  have heq : h S₂ = h S₁ := by
    by_contra hne
    simp [algoPacEval, hne] at hacc
  have hacc₁ : (covarianceCommitmentScheme h).Accepts S₁ (h S₁) () :=
    (covarianceCommitmentScheme_accepts_iff h S₁ (h S₁)).mpr rfl
  have hacc₂ : (covarianceCommitmentScheme h).Accepts S₂ (h S₁) () :=
    (covarianceCommitmentScheme_accepts_iff h S₂ (h S₁)).mpr heq
  have hSeq : S₂ = S₁ := hbind (h S₁) S₂ () S₁ () hacc₂ hacc₁
  subst hSeq
  refine ⟨rfl, ?_⟩
  simp only [algoPacEval, ↓reduceIte, Option.some.injEq] at hacc
  exact hacc.symm

/-- Distributional soundness of Algorithm 2 (`main.tex:518-520, 1403-1418`): for any fixed input
`x` and positive-definite covariance `S`, evaluating `s ↦ M x + (choleskyFactor hS) s` on a
standard Gaussian seed `s ~ N(0_d, I_d)` produces the exact multivariate Gaussian `N(M x, S)`. -/
theorem algoPacEval_law_eq_multivariateGaussian {X : Type*} {d : ℕ}
    (M : X → EuclideanSpace ℝ (Fin d)) (x : X)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun s ↦ M x + (choleskyFactor hS).toEuclideanLin s) =
      multivariateGaussian (M x) S := by
  have hcomm : (fun s ↦ M x + (choleskyFactor hS).toEuclideanLin s) =
      fun s ↦ (choleskyFactor hS).toEuclideanLin s + M x := by
    funext s
    exact add_comm _ _
  rw [hcomm]
  exact map_affine_stdGaussian_of_mul_transpose_eq (choleskyFactor_mul_transpose hS) (M x)

/-- **End-to-End Verifiable PAC Privacy Theorem** (`main.tex:453-466, 513-521, 566-688, 1381-1418`):
Under an orthogonal PCA basis `A` with positive coordinate variances `σ_i = Var[(A M(X))_i; D]`,
privacy budget `β > 0`, and collision-free digest `h`:
1. The rotated Algorithm 3 covariance `Srot = Aᵀ * anisotropicCovariance σ β * A` is symmetric
   positive definite, so its Cholesky factor `A_chol` exists uniquely.
2. Any Stage 2 proof accepted against `h(Srot)` uses the exact committed matrix `Srot`.
3. Evaluating `f_PAC` on a standard Gaussian seed `s ~ N(0_d, I_d)` realizes the additive
   Gaussian mechanism `x ↦ N(M(x), Srot)` identically.
4. The resulting mechanism satisfies `MI(X; M(X) + B) ≤ β` and is `(δ, ρ, D)`-PAC private
   whenever `priorSuccessBound D ρ + √(β / 2) ≤ 1 - δ`. -/
theorem end_to_end_verifiable_pac_privacy {X Digest : Type*} [MeasurableSpace X]
    [DecidableEq Digest] {d : ℕ} [NeZero d]
    (D : Measure X) [IsProbabilityMeasure D]
    (M : X → EuclideanSpace ℝ (Fin d)) (hM : Measurable M) (hmem : MemLp M 2 D)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * Aᵀ = 1)
    {h : Matrix (Fin d) (Fin d) ℝ → Digest} (hh : Function.Injective h)
    (ρ : RewardFn X) (hρ : MeasurableSet (pacWinSet ρ))
    {β δ : ℝ} (hβ : 0 < β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hσ_pos : ∀ i : Fin d, 0 < Var[fun x ↦ (A.toEuclideanLin (M x)) i; D])
    (hgap : priorSuccessBound D ρ + Real.sqrt (β / 2) ≤ 1 - δ) :
    let σ : Fin d → ℝ := fun i ↦ Var[fun x ↦ (A.toEuclideanLin (M x)) i; D]
    let Srot : Matrix (Fin d) (Fin d) ℝ := Aᵀ * anisotropicCovariance σ β * A
    ∃ hS : Srot.PosDef,
      (∀ x, (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun s ↦ M x + (choleskyFactor hS).toEuclideanLin s) =
          gaussianAdditiveKernel M hM Srot x) ∧
      (∀ (x : X) (s : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ)
        (hS₂ : S₂.PosDef) (out : EuclideanSpace ℝ (Fin d)),
        algoPacEval M h (h Srot) x s hS₂ = some out →
          S₂ = Srot ∧ out = M x + (choleskyFactor hS).toEuclideanLin s) ∧
      mutualInfo D (gaussianAdditiveKernel M hM Srot) ≤ ENNReal.ofReal β ∧
      IsPACPrivate D (gaussianAdditiveKernel M hM Srot) ρ δ := by
  intro σ Srot
  obtain ⟨hS, hmi⟩ := algoFh_mutualInfo_le_beta D M hM hmem A hA hβ hσ_pos
  have hbind := covarianceCommitmentScheme_perfectlyBinding_of_injective hh
  refine ⟨hS, ?_, ?_, hmi, ?_⟩
  · intro x
    rw [gaussianAdditiveKernel_apply]
    exact algoPacEval_law_eq_multivariateGaussian M x hS
  · intro x s S₂ hS₂ out hacc
    exact algoPacEval_binding M hbind x s hS hS₂ hacc
  · exact isPACPrivate_of_mutualInfo_le D (gaussianAdditiveKernel M hM Srot) ρ hρ hβ.le
      hδ₀ hδ₁ hmi hgap

end TwoStageProtocol

section ZKKMeans

/-- Constant-size masked cluster representation (`main.tex:821-824`): each cluster stores all `m`
points paired with a boolean indicating membership in that cluster. -/
abbrev MaskedGroup (n m : ℕ) := Fin m → EuclideanSpace ℝ (Fin n) × Bool

/-- Active point indices in a masked cluster. -/
def maskedGroupActiveSet {n m : ℕ} (g : MaskedGroup n m) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ (g j).2 = true

/-- Number of active points in a masked cluster computed via a fixed-size loop over `Fin m`. -/
def maskedGroupCount {n m : ℕ} (g : MaskedGroup n m) : ℕ :=
  ∑ j : Fin m, if (g j).2 then 1 else 0

/-- Sum of active points in a masked cluster computed via a fixed-size loop over `Fin m`. -/
def maskedGroupSum {n m : ℕ} (g : MaskedGroup n m) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m, if (g j).2 then (g j).1 else 0

/-- Centroid of a masked cluster, returning `fallback` if the cluster is empty. -/
noncomputable def maskedGroupCentroid {n m : ℕ} (fallback : EuclideanSpace ℝ (Fin n))
    (g : MaskedGroup n m) : EuclideanSpace ℝ (Fin n) :=
  if maskedGroupCount g = 0 then fallback
  else ((maskedGroupCount g : ℝ)⁻¹) • maskedGroupSum g

/-- Fixed-size masked count equals the cardinality of the active index subset. -/
theorem maskedGroupCount_eq_card_active {n m : ℕ} (g : MaskedGroup n m) :
    maskedGroupCount g = (maskedGroupActiveSet g).card := by
  simp only [maskedGroupCount, maskedGroupActiveSet, Finset.card_filter]

/-- Fixed-size masked sum equals the sum over active indices (`main.tex:821-824`). -/
theorem maskedGroupSum_eq_sum_active {n m : ℕ} (g : MaskedGroup n m) :
    maskedGroupSum g = ∑ j ∈ maskedGroupActiveSet g, (g j).1 := by
  simp [maskedGroupSum, maskedGroupActiveSet, Finset.sum_filter]

/-- Deterministic ZK $K$-means initial centroids (`main.tex:820`): the first `K` points of `X`. -/
def zkKMeansInitCentroids {n m K : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n)) (hKm : K ≤ m) :
    Fin K → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ X ⟨k.1, lt_of_lt_of_le k.2 hKm⟩

/-- Deterministic ZK $K$-means initial round-robin cluster assignment (`main.tex:821`): point
`X[j]` is assigned to cluster `j % K`. -/
def zkKMeansInitGroups {n m K : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n)) :
    Fin K → MaskedGroup n m :=
  fun k j ↦ (X j, decide (j.1 % K = k.1))

/-- Every data point belongs to a unique cluster under the initial round-robin assignment
(`main.tex:821`). -/
theorem zkKMeansInitGroups_unique_cluster {n m K : ℕ} [NeZero K]
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ∃! k : Fin K, (zkKMeansInitGroups X k j).2 = true := by
  refine ⟨⟨j.1 % K, Nat.mod_lt j.1 (NeZero.pos K)⟩, ?_, ?_⟩
  · simp [zkKMeansInitGroups]
  · intro k hk
    simp only [zkKMeansInitGroups, decide_eq_true_eq] at hk
    exact Fin.ext hk.symm

private theorem exists_nearestCentroid {n K : ℕ} [NeZero K]
    (centroids : Fin K → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ m : ℕ, ∃ hm : m < K,
      ∀ k' : Fin K, ‖x - centroids ⟨m, hm⟩‖ ^ 2 ≤ ‖x - centroids k'‖ ^ 2 := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin K ↦ ‖x - centroids k‖ ^ 2) Finset.univ_nonempty
  exact ⟨k₀.1, k₀.2, fun k' ↦ hk₀ k' (Finset.mem_univ k')⟩

/-- Nearest-centroid index with deterministic smallest-index tie-breaking. -/
noncomputable def nearestCentroid {n K : ℕ} [NeZero K]
    (centroids : Fin K → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : Fin K := by
  classical
  exact ⟨Nat.find (exists_nearestCentroid centroids x),
    (Nat.find_spec (exists_nearestCentroid centroids x)).1⟩

/-- The chosen nearest centroid minimizes squared Euclidean distance among all centroids. -/
theorem nearestCentroid_min {n K : ℕ} [NeZero K]
    (centroids : Fin K → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (k' : Fin K) :
    ‖x - centroids (nearestCentroid centroids x)‖ ^ 2 ≤ ‖x - centroids k'‖ ^ 2 := by
  classical
  unfold nearestCentroid
  exact (Nat.find_spec (exists_nearestCentroid centroids x)).2 k'

/-- Constant-size masked cluster assignment step in ZK $K$-means (`main.tex:821-824`). -/
noncomputable def zkKMeansAssign {n m K : ℕ} [NeZero K]
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (centroids : Fin K → EuclideanSpace ℝ (Fin n)) : Fin K → MaskedGroup n m :=
  fun k j ↦ (X j, decide (nearestCentroid centroids (X j) = k))

/-- One deterministic Lloyd iteration of ZK $K$-means. -/
noncomputable def zkKMeansStep {n m K : ℕ} [NeZero K]
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (centroids : Fin K → EuclideanSpace ℝ (Fin n)) : Fin K → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ maskedGroupCentroid (centroids k) (zkKMeansAssign X centroids k)

/-- Fixed-iteration deterministic ZK $K$-means (`main.tex:827`): executes exactly `T` Lloyd
iterations starting from the first `K` points of `X`. -/
noncomputable def zkKMeans {n m K : ℕ} [NeZero K] (T : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (hKm : K ≤ m) : Fin K → EuclideanSpace ℝ (Fin n) :=
  (zkKMeansStep X)^[T] (zkKMeansInitCentroids X hKm)

/-- In every assignment step, each point `X[j]` is active in a unique masked cluster. -/
theorem zkKMeansAssign_unique_cluster {n m K : ℕ} [NeZero K]
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (centroids : Fin K → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ∃! k : Fin K, (zkKMeansAssign X centroids k j).2 = true := by
  refine ⟨nearestCentroid centroids (X j), ?_, ?_⟩
  · simp [zkKMeansAssign]
  · intro k hk
    simp only [zkKMeansAssign, decide_eq_true_eq] at hk
    exact hk.symm

/-- Every point assigned to cluster `k` attains the minimum squared Euclidean distance to
`centroids k`. -/
theorem zkKMeansAssign_nearest {n m K : ℕ} [NeZero K]
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (centroids : Fin K → EuclideanSpace ℝ (Fin n)) {k : Fin K} {j : Fin m}
    (hmem : (zkKMeansAssign X centroids k j).2 = true) (k' : Fin K) :
    ‖X j - centroids k‖ ^ 2 ≤ ‖X j - centroids k'‖ ^ 2 := by
  simp only [zkKMeansAssign, decide_eq_true_eq] at hmem
  rw [← hmem]
  exact nearestCentroid_min centroids (X j) k'

end ZKKMeans

section SVMCanonicalization

/-- Affine hyperplane `{z ∈ ℝⁿ | ⟪w, z⟫ + b = 0}` defined by an SVM model `(w, b)`
(`main.tex:833`). -/
def svmHyperplane {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ⟪w, z⟫ + b = 0}

/-- Scale invariance of SVM hyperplanes (`main.tex:834`): if `z` lies on `w · z + b = 0`, then
`z` also lies on `(λ w) · z + λ b = 0` for every real scalar `λ`. -/
theorem svmHyperplane_smul_subset {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b lam : ℝ) :
    svmHyperplane w b ⊆ svmHyperplane (lam • w) (lam * b) := by
  intro z hz
  change ⟪lam • w, z⟫ + lam * b = 0
  rw [inner_smul_left, conj_trivial]
  have hz' : ⟪w, z⟫ + b = 0 := hz
  calc lam * ⟪w, z⟫ + lam * b = lam * (⟪w, z⟫ + b) := by ring
    _ = 0 := by rw [hz', mul_zero]

/-- For every nonzero scalar `λ ≠ 0`, `(λ w, λ b)` defines the exact same SVM hyperplane as
`(w, b)` (`main.tex:834`). -/
theorem svmHyperplane_smul_eq {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    svmHyperplane (lam • w) (lam * b) = svmHyperplane w b := by
  refine Set.Subset.antisymm ?_ (svmHyperplane_smul_subset w b lam)
  intro z hz
  have hsub := svmHyperplane_smul_subset (lam • w) (lam * b) lam⁻¹ hz
  simpa [smul_smul, inv_mul_cancel₀ hlam, ← mul_assoc] using hsub

/-- Unit-norm normalization `(w / ‖w‖, b / ‖w‖)` of an SVM model (`main.tex:836`). -/
noncomputable def svmNormalize {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  (‖w‖⁻¹ • w, ‖w‖⁻¹ * b)

/-- Normalization yields a unit normal vector whenever `w ≠ 0` (`main.tex:836`). -/
theorem svmNormalize_norm_eq_one {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) (b : ℝ) :
    ‖(svmNormalize w b).1‖ = 1 := by
  simp only [svmNormalize, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)

/-- Normalization preserves the SVM separating hyperplane whenever `w ≠ 0`. -/
theorem svmNormalize_hyperplane_eq {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) (b : ℝ) :
    svmHyperplane (svmNormalize w b).1 (svmNormalize w b).2 = svmHyperplane w b :=
  svmHyperplane_smul_eq w b (inv_ne_zero (norm_ne_zero_iff.mpr hw))

/-- Reference-vector sign alignment of an SVM model `(w, b)` relative to `w₀`. -/
noncomputable def svmAlignToRef {n : ℕ} (w₀ w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  if 0 ≤ ⟪w, w₀⟫ then (w, b) else (-w, -b)

/-- Sign alignment preserves norm, hyperplane, and ensures `⟪w', w₀⟫ ≥ 0`. -/
theorem svmAlignToRef_spec {n : ℕ} (w₀ w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    ‖(svmAlignToRef w₀ w b).1‖ = ‖w‖ ∧
    svmHyperplane (svmAlignToRef w₀ w b).1 (svmAlignToRef w₀ w b).2 = svmHyperplane w b ∧
    0 ≤ ⟪(svmAlignToRef w₀ w b).1, w₀⟫ := by
  unfold svmAlignToRef
  split_ifs with h
  · exact ⟨rfl, rfl, h⟩
  · refine ⟨norm_neg w, ?_, ?_⟩
    · simpa using svmHyperplane_smul_eq w b (by norm_num : (-1 : ℝ) ≠ 0)
    · rw [inner_neg_left]
      linarith

/-- Pairwise nonnegative inner product inside an acute cone around a unit reference vector `w₀`:
if unit vectors `u, v` satisfy `1 / √2 ≤ ⟪u, w₀⟫` and `1 / √2 ≤ ⟪v, w₀⟫`, then `0 ≤ ⟪u, v⟫`. -/
theorem svm_pairwise_nonneg_of_acute_cone {n : ℕ} {w₀ u v : EuclideanSpace ℝ (Fin n)}
    (hw₀ : ‖w₀‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hu₀ : 1 / Real.sqrt 2 ≤ ⟪u, w₀⟫) (hv₀ : 1 / Real.sqrt 2 ≤ ⟪v, w₀⟫) :
    0 ≤ ⟪u, v⟫ := by
  let a : ℝ := ⟪u, w₀⟫
  let b : ℝ := ⟪v, w₀⟫
  let uPerp : EuclideanSpace ℝ (Fin n) := u - a • w₀
  let vPerp : EuclideanSpace ℝ (Fin n) := v - b • w₀
  have hw₀_sq : ⟪w₀, w₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hw₀, one_pow]
  have huPerp_orth : ⟪uPerp, w₀⟫ = 0 := by
    simp [uPerp, a, inner_sub_left, inner_smul_left, hw₀]
  have hvPerp_orth : ⟪vPerp, w₀⟫ = 0 := by
    simp [vPerp, b, inner_sub_left, inner_smul_left, hw₀]
  have hu_norm_sq : ‖uPerp‖ ^ 2 = 1 - a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hsplit : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    simp only [uPerp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, hw₀_sq, real_inner_comm u w₀, hsplit]
    dsimp only [a]
    ring
  have hv_norm_sq : ‖vPerp‖ ^ 2 = 1 - b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hsplit : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    simp only [vPerp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, hw₀_sq, real_inner_comm v w₀, hsplit]
    dsimp only [b]
    ring
  have ha_sq : (1 : ℝ) / 2 ≤ a ^ 2 := by
    have hpos : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    have h := mul_self_le_mul_self hpos hu₀
    rw [← sq, ← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h
  have hb_sq : (1 : ℝ) / 2 ≤ b ^ 2 := by
    have hpos : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    have h := mul_self_le_mul_self hpos hv₀
    rw [← sq, ← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h
  have ha_nonneg : 0 ≤ a := le_trans (by positivity) hu₀
  have hb_nonneg : 0 ≤ b := le_trans (by positivity) hv₀
  have hinner_decomp : ⟪u, v⟫ = a * b + ⟪uPerp, vPerp⟫ := by
    have hu_eq : u = a • w₀ + uPerp := by simp [uPerp]
    have hv_eq : v = b • w₀ + vPerp := by simp [vPerp]
    conv_lhs => rw [hu_eq, hv_eq]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, conj_trivial, hw₀_sq,
      real_inner_comm vPerp w₀, hvPerp_orth, huPerp_orth]
    ring
  have hcs : |⟪uPerp, vPerp⟫| ≤ ‖uPerp‖ * ‖vPerp‖ := abs_real_inner_le_norm uPerp vPerp
  have hprod_sq : (‖uPerp‖ * ‖vPerp‖) ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow, hu_norm_sq, hv_norm_sq, mul_pow]
    nlinarith [ha_sq, hb_sq]
  have hprod_le : ‖uPerp‖ * ‖vPerp‖ ≤ a * b := by
    nlinarith [mul_nonneg (norm_nonneg uPerp) (norm_nonneg vPerp), mul_nonneg ha_nonneg hb_nonneg]
  have hneg : -(a * b) ≤ ⟪uPerp, vPerp⟫ := by
    have := neg_le_of_abs_le hcs
    linarith
  linarith

/-- Sharpness obstruction for `main.tex:836`: for three unit vectors at `0°`, `60°`, and `120°`
in `ℝ²`, no choice of signs `ε_i ∈ {±1}` makes all pairwise inner products nonnegative. -/
theorem svm_pairwise_nonneg_obstruction :
    ∃ v : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖v i‖ = 1) ∧
      ∀ ε : Fin 3 → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
        ∃ i j : Fin 3, ⟪ε i • v i, ε j • v j⟫ < 0 := by
  let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
  let v2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v0, v1, v2]
  have hnorm_of_sq : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ^ 2 = 1 → ‖w‖ = 1 := fun w h ↦ by
    nlinarith [norm_nonneg w]
  refine ⟨v, ?_, ?_⟩
  · intro i
    fin_cases i
    · apply hnorm_of_sq
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [v, v0]
    · apply hnorm_of_sq
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [v, v1, Fin.sum_univ_two]
      norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · apply hnorm_of_sq
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [v, v2, Fin.sum_univ_two]
      norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · intro ε hε
    by_contra hall
    push Not at hall
    have h01 : 0 ≤ ⟪ε 0 • v 0, ε 1 • v 1⟫ := hall 0 1
    have h12 : 0 ≤ ⟪ε 1 • v 1, ε 2 • v 2⟫ := hall 1 2
    have h20 : 0 ≤ ⟪ε 2 • v 2, ε 0 • v 0⟫ := hall 2 0
    have hdot01 : ⟪v 0, v 1⟫ = 1 / 2 := by
      simp [v, v0, v1, PiLp.inner_apply, Fin.sum_univ_two]
    have hdot12 : ⟪v 1, v 2⟫ = 1 / 2 := by
      simp [v, v1, v2, PiLp.inner_apply, Fin.sum_univ_two]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hdot20 : ⟪v 2, v 0⟫ = -1 / 2 := by
      simp [v, v2, v0, PiLp.inner_apply, Fin.sum_univ_two]
    have hesq : ∀ i : Fin 3, ε i ^ 2 = 1 := fun i ↦ by
      rcases hε i with h | h <;> rw [h] <;> norm_num
    have hprod_nonneg : 0 ≤
        ⟪ε 0 • v 0, ε 1 • v 1⟫ * ⟪ε 1 • v 1, ε 2 • v 2⟫ * ⟪ε 2 • v 2, ε 0 • v 0⟫ :=
      mul_nonneg (mul_nonneg h01 h12) h20
    have hprod_neg :
        ⟪ε 0 • v 0, ε 1 • v 1⟫ * ⟪ε 1 • v 1, ε 2 • v 2⟫ * ⟪ε 2 • v 2, ε 0 • v 0⟫ =
          -1 / 8 := by
      simp only [inner_smul_left, inner_smul_right, conj_trivial, hdot01, hdot12, hdot20]
      have h0 := hesq 0
      have h1 := hesq 1
      have h2 := hesq 2
      have hfactor :
          (ε 1 * (ε 0 * (1 / 2))) * (ε 2 * (ε 1 * (1 / 2))) * (ε 0 * (ε 2 * (-1 / 2))) =
            (ε 0 ^ 2) * (ε 1 ^ 2) * (ε 2 ^ 2) * (-1 / 8) := by ring
      rw [hfactor, h0, h1, h2]
      ring
    linarith

end SVMCanonicalization

section DatabaseStatistics

/-- A database record with `k` real-valued attributes (`main.tex:876`). -/
abbrev DbRecord (k : ℕ) := Fin k → ℝ

/-- Recursive database filter syntax (`eq:recur`, `main.tex:900`):
`φ = ∅ | Attribute > x | Attribute = x | ¬ φ | φ ∧ φ`. -/
inductive DbFilter (k : ℕ) where
  /-- Empty filter selecting no records (`∅`). -/
  | empty : DbFilter k
  /-- Strict lower bound `Attribute > x`. -/
  | gt (attr : Fin k) (x : ℝ) : DbFilter k
  /-- Exact equality `Attribute = x`. -/
  | eq (attr : Fin k) (x : ℝ) : DbFilter k
  /-- Logical negation `¬ φ`. -/
  | not (φ : DbFilter k) : DbFilter k
  /-- Logical conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : DbFilter k) : DbFilter k

/-- Boolean evaluation semantics of a recursive filter on a database record. -/
noncomputable def DbFilter.eval {k : ℕ} : DbFilter k → DbRecord k → Bool
  | .empty, _ => false
  | .gt attr x, r => by classical exact decide (x < r attr)
  | .eq attr x, r => by classical exact decide (r attr = x)
  | .not φ, r => !(φ.eval r)
  | .and φ₁ φ₂, r => φ₁.eval r && φ₂.eval r

/-- Select all rows of a database satisfying filter `φ`. -/
noncomputable def dbFilterRows {k : ℕ} (db : List (DbRecord k)) (φ : DbFilter k) :
    List (DbRecord k) :=
  db.filter (φ.eval)

/-- Arithmetic average of a list of real numbers (`0` on the empty list) (`main.tex:897`). -/
noncomputable def dbAverage (xs : List ℝ) : ℝ :=
  if xs.length = 0 then 0 else xs.sum / (xs.length : ℝ)

/-- Exact median of a list of real numbers after sorting (`0` on the empty list; middle element
for odd length, mean of the two middle elements for even length) (`main.tex:897`). -/
noncomputable def dbMedian (xs : List ℝ) : ℝ := by
  classical
  let s := xs.mergeSort (fun a b ↦ decide (a ≤ b))
  exact if s.length = 0 then 0
    else if s.length % 2 = 1 then s.getD (s.length / 2) 0
    else (s.getD (s.length / 2 - 1) 0 + s.getD (s.length / 2) 0) / 2

/-- Database query mechanism `M_T : DbFilter k → ℝⁿ` (`main.tex:914-930`) evaluating a tuple `T`
of `(aggregation, attribute)` queries over rows matching filter `φ`. -/
noncomputable def dbMechanism {k n : ℕ} (db : List (DbRecord k))
    (T : Fin n → (List ℝ → ℝ) × Fin k) (φ : DbFilter k) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (T i).1 ((dbFilterRows db φ).map (fun r ↦ r (T i).2))

/-- Fixed-size ZK `Formula` (`main.tex:942-949`): a vector of length `2 * k` specifying coordinate
half-open intervals `f[2j] ≤ Attribute[j] < f[2j + 1]`. -/
abbrev DbFormula (k : ℕ) := Fin (2 * k) → ℝ

/-- Semantics of a fixed-size `DbFormula` (`main.tex:943-948`). -/
noncomputable def DbFormula.eval {k : ℕ} (f : DbFormula k) (r : DbRecord k) : Bool := by
  classical
  exact decide (∀ j : Fin k,
    f ⟨2 * j.1, by omega⟩ ≤ r j ∧ r j < f ⟨2 * j.1 + 1, by omega⟩)

/-- Compile a single half-open interval `lo ≤ Attribute[j] < hi` into `DbFilter` (`eq:recur`). -/
def DbFilter.halfOpenInterval {k : ℕ} (j : Fin k) (lo hi : ℝ) : DbFilter k :=
  .and
    (.not (.and (.not (.gt j lo)) (.not (.eq j lo))))
    (.and (.not (.gt j hi)) (.not (.eq j hi)))

/-- Compile a fixed-size `DbFormula k` into an equivalent recursive `DbFilter k`. -/
def DbFormula.toFilter {k : ℕ} (f : DbFormula k) : DbFilter k :=
  (List.finRange k).foldr
    (fun j acc ↦ .and (.halfOpenInterval j (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩))
      acc)
    (.not .empty)

/-- Faithfulness of fixed-size `Formula` compilation (`main.tex:900, 942-949`): for every
`f : DbFormula k` and every record `r`, the compiled recursive filter `f.toFilter` has identical
Boolean semantics to `f.eval`. -/
theorem dbFormula_toFilter_eval {k : ℕ} (f : DbFormula k) (r : DbRecord k) :
    (f.toFilter).eval r = f.eval r := by
  classical
  have hfold : ∀ (l : List (Fin k)),
      ((l.foldr
        (fun j acc ↦
          DbFilter.and
            (.halfOpenInterval j (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩)) acc)
        (.not .empty)).eval r = true) ↔
      ∀ j ∈ l, f ⟨2 * j.1, by omega⟩ ≤ r j ∧ r j < f ⟨2 * j.1 + 1, by omega⟩ := by
    intro l
    induction l with
    | nil =>
      simp [DbFilter.eval]
    | cons a t ih =>
      simp only [List.foldr_cons, DbFilter.eval, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp,
        ih]
      have hhead : (DbFilter.halfOpenInterval a (f ⟨2 * a.1, by omega⟩)
          (f ⟨2 * a.1 + 1, by omega⟩)).eval r = true ↔
          f ⟨2 * a.1, by omega⟩ ≤ r a ∧ r a < f ⟨2 * a.1 + 1, by omega⟩ := by
        simp only [DbFilter.halfOpenInterval, DbFilter.eval, Bool.and_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]
        constructor
        · rintro ⟨hlo, hhi1, hhi2⟩
          refine ⟨?_, ?_⟩
          · rcases hlo with hlt | heq
            · exact le_of_lt hlt
            · exact le_of_eq heq.symm
          · exact lt_of_le_of_ne (not_lt.mp hhi1) hhi2
        · rintro ⟨hlo, hhi⟩
          refine ⟨?_, not_lt.mpr (le_of_lt hhi), ne_of_lt hhi⟩
          rcases lt_or_eq_of_le hlo with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr heq.symm
      rw [hhead]
  apply Bool.eq_iff_iff.mpr
  rw [DbFormula.toFilter, hfold]
  simp [DbFormula.eval, List.mem_finRange]

/-- The worked 4-row Back-to-the-Future database from `main.tex:877-891` with attributes
`0 = Age` and `1 = Wealth`: Marty `(17, 10000)`, Emmett `(65, 140000)`, Biff `(19, 6000)`,
Lorraine `(47, 50000)`. -/
def exampleDatabase : List (DbRecord 2) :=
  [![17, 10000], ![65, 140000], ![19, 6000], ![47, 50000]]

/-- Exact average Age over rows with `Age > 25` in `exampleDatabase` is `56` (contrasting with the
unfiltered average `37` printed on `main.tex:936`). -/
theorem exampleDatabase_age_gt_25_average :
    dbAverage ((dbFilterRows exampleDatabase (.gt 0 25)).map (fun r ↦ r 0)) = 56 ∧
    dbAverage (exampleDatabase.map (fun r ↦ r 0)) = 37 := by
  classical
  have hfilt : dbFilterRows exampleDatabase (.gt 0 25) = [![65, 140000], ![47, 50000]] := by
    simp [dbFilterRows, exampleDatabase, DbFilter.eval]
    norm_num
  rw [hfilt]
  simp only [List.map_cons, List.map_nil, Matrix.cons_val_zero, dbAverage, List.length_cons,
    List.length_nil, List.sum_cons, List.sum_nil, exampleDatabase]
  norm_num

/-- Exact median Wealth over rows with `Age > 25` in `exampleDatabase` is `95000` (contrasting
with `200000` printed on `main.tex:937`). -/
theorem exampleDatabase_age_gt_25_median :
    dbMedian ((dbFilterRows exampleDatabase (.gt 0 25)).map (fun r ↦ r 1)) = 95000 := by
  classical
  have hfilt : dbFilterRows exampleDatabase (.gt 0 25) = [![65, 140000], ![47, 50000]] := by
    simp [dbFilterRows, exampleDatabase, DbFilter.eval]
    norm_num
  rw [hfilt]
  simp only [List.map_cons, List.map_nil, Matrix.cons_val_one, Matrix.cons_val_zero, dbMedian]
  set s := ([140000, 50000] : List ℝ).mergeSort (fun a b ↦ decide (a ≤ b))
  have hperm : s.Perm [140000, 50000] := List.mergeSort_perm _ _
  have hpair : s.Pairwise (fun a b : ℝ ↦ a ≤ b) := by
    have hp := List.pairwise_mergeSort' (r := fun a b : ℝ ↦ a ≤ b) [140000, 50000]
    simpa only [s, decide_eq_true_eq] using hp
  have hlen : s.length = 2 := hperm.length_eq
  have hsort : s = [50000, 140000] := by
    rcases hs : s with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp [hs] at hlen
    · simp [hs] at hlen
    · rw [hs] at hperm hpair
      have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b (by simp)
      have ha_mem : a ∈ ([140000, 50000] : List ℝ) := hperm.subset (by simp)
      have hb_mem : b ∈ ([140000, 50000] : List ℝ) := hperm.subset (by simp)
      have hsum : a + b = 140000 + 50000 := by
        simpa using hperm.sum_eq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem hb_mem
      rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
      · linarith
      · linarith
      · rfl
      · linarith
    · simp [hs] at hlen
  rw [hsort]
  norm_num

/-- Worked `Formula` example (`main.tex:950`): `[26, 100, 0, 100000]` selects exclusively Lorraine
`(47, 50000)` from `exampleDatabase`. -/
theorem exampleDatabase_formula_selects_lorraine :
    let f : DbFormula 2 := ![26, 100, 0, 100000]
    dbFilterRows exampleDatabase f.toFilter = [![47, 50000]] := by
  classical
  intro f
  have hcongr : dbFilterRows exampleDatabase f.toFilter =
      exampleDatabase.filter (fun r ↦ f.eval r) := by
    simp only [dbFilterRows]
    congr 1
    funext r
    exact dbFormula_toFilter_eval f r
  rw [hcongr]
  simp [exampleDatabase, DbFormula.eval, f]
  norm_num

end DatabaseStatistics

section NonVacuityWitnesses

/-- Concrete non-degenerate `2 × 2` non-diagonal Cholesky witness:
`S = [[4, 2], [2, 5]]` is positive definite with unique Cholesky factor `A = [[2, 0], [1, 2]]`. -/
theorem witness_cholesky_nondiagonal_2x2 :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 4
      | 0, 1 => 2
      | 1, 0 => 2
      | _, _ => 5
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 2
      | 0, 1 => 0
      | 1, 0 => 1
      | _, _ => 2
    ∃ hS : S.PosDef, choleskyFactor hS = A ∧ A * Aᵀ = S := by
  intro S A
  have hMul : A * Aᵀ = S := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, S, Matrix.mul_apply, Function.swap, Fin.sum_univ_two] <;> norm_num
  have hTri : A.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hDiag : ∀ i : Fin 2, 0 < A i i := by
    intro i
    fin_cases i <;> simp [A]
  have hS : S.PosDef := by
    have hunit : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular A hTri]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hDiag i).ne')
    have hinj : Function.Injective A.vecMul := Matrix.vecMul_injective_of_isUnit hunit
    rw [← hMul]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self A hinj
  exact ⟨hS, (eq_choleskyFactor_of_mul_transpose_eq hS hTri hDiag hMul).symm, hMul⟩

/-- Concrete non-degenerate joint-hypothesis witness for `end_to_end_verifiable_pac_privacy`
on `X = Fin 4` (uniform prior), `d = 2`, non-constant mechanism `M`, equality reward `ρ`,
`β = 1 / 8`, and `δ = 1 / 2`. -/
theorem witness_end_to_end_pac_privacy :
    let D : Measure (Fin 4) := Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))
    let M : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun x ↦
      WithLp.toLp 2 fun i ↦ if i.1 = 0 then (x.1 : ℝ) else ((x.1 % 2 : ℕ) : ℝ)
    let ρ : RewardFn (Fin 4) := eqReward (Fin 4)
    ∃ hM : Measurable M,
      (anisotropicCovariance
        (fun i : Fin 2 ↦ Var[fun x ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (M x)) i; D])
        (1 / 8)).PosDef ∧
      IsPACPrivate D (gaussianAdditiveKernel M hM
        (anisotropicCovariance
          (fun i : Fin 2 ↦ Var[fun x ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (M x)) i; D])
          (1 / 8))) ρ (1 / 2) := by
  intro D M ρ
  have : IsProbabilityMeasure D := ⟨by
    change Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)) Set.univ = 1
    rw [Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self]⟩
  have hM : Measurable M := measurable_of_finite M
  have hmem : MemLp M 2 D := MemLp.of_discrete
  have hρ : MeasurableSet (pacWinSet ρ) := MeasurableSet.of_discrete
  have hD_sing : ∀ x : Fin 4, D.real {x} = 1 / 4 := by
    intro x
    rw [Measure.real]
    change ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) {x}).toReal = 1 / 4
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x)]
    simp
  have hprior : priorSuccessBound D ρ ≤ 1 / 4 := by
    refine priorSuccessBound_le D ρ fun x' ↦ ?_
    have hset : {x : Fin 4 | ρ x x' = 1} = {x'} := by
      ext x
      exact eqReward_eq_one_iff x x'
    rw [hset, hD_sing x']
  have hgap : priorSuccessBound D ρ + Real.sqrt ((1 / 8 : ℝ) / 2) ≤ 1 - (1 / 2 : ℝ) := by
    have hsq : Real.sqrt ((1 / 8 : ℝ) / 2) = 1 / 4 := by
      rw [show (1 / 8 : ℝ) / 2 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hσ_pos : ∀ i : Fin 2,
      0 < Var[fun x ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (M x)) i; D] := by
    intro i
    have hf_eq : (fun x : Fin 4 ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (M x)) i) =
        fun x : Fin 4 ↦ M x i := by
      funext x
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]
    rw [hf_eq, variance_eq_integral (measurable_of_finite _).aemeasurable]
    have hint_eq : ∀ g : Fin 4 → ℝ, ∫ x, g x ∂D = (∑ x : Fin 4, g x) / 4 := by
      intro g
      rw [integral_fintype (Integrable.of_finite)]
      simp only [hD_sing, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hint_eq, hint_eq]
    fin_cases i
    · simp only [M, Fin.sum_univ_four, Fin.val_zero, ↓reduceIte, Fin.val_one, Fin.val_two]
      norm_num
    · simp only [M, Fin.sum_univ_four, Fin.val_one, one_ne_zero, ↓reduceIte, Fin.val_zero,
        Fin.val_two]
      norm_num
  have hmain := end_to_end_verifiable_pac_privacy D M hM hmem (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (by simp) (h := id) Function.injective_id ρ hρ (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hσ_pos hgap
  rcases hmain with ⟨hS, _, _, _, hpac⟩
  have hS' : (anisotropicCovariance
      (fun i : Fin 2 ↦ Var[fun x ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (M x)) i; D])
      (1 / 8)).PosDef := by
    simpa using hS
  refine ⟨hM, hS', ?_⟩
  simpa using hpac

end NonVacuityWitnesses

end Papers.arxiv_2602_11954
