module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chakshu Baweja, "Earth-baseline VLBI
   restores the observability of a lunar surface station in joint orbit-and-clock
   determination", arXiv:2607.02566 (v1), https://arxiv.org/abs/2607.02566. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Congruence
public import Papers.arxiv_2607_02566.FisherInformation
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Internal Datum Defect: Theorem 1 (`thm:rigid`) and Clock-Sync Reduction

This module formalizes the lunar PNT cluster configuration space, the six infinitesimal
rigid-body generators, the exact lunar-local range Jacobian (`HasFDerivAt`), Theorem 1
(`thm:rigid`), the clock-offset kernel and clock-sync closure (`§3.2`), and the sparse
three-satellite one-way pseudorange coupling (`§4.3`) from `arXiv:2607.02566v1`.

## Main declarations

* `Papers.«arxiv-2607.02566».ClusterIdx`, `Papers.«arxiv-2607.02566».stationIdx`,
  `Papers.«arxiv-2607.02566».satIdx`, `Papers.«arxiv-2607.02566».PosCoord`,
  `Papers.«arxiv-2607.02566».StateCoord`, `Papers.«arxiv-2607.02566».PairIdx`:
  lunar PNT cluster indices, position/clock coordinates (`card (StateCoord K) = 4 * (K + 1)`),
  and station-to-satellite plus inter-satellite range pairs.
* `Papers.«arxiv-2607.02566».clusterCentroid`, `Papers.«arxiv-2607.02566».transGen`,
  `Papers.«arxiv-2607.02566».rotGen`, `Papers.«arxiv-2607.02566».rigidGen`,
  `Papers.«arxiv-2607.02566».span_rigidGen_eq_trivialFlexSubmodule`: centroid and the six
  rigid-body generators, spanning `EuclideanGeometry.trivialFlexSubmodule p`.
* `Papers.«arxiv-2607.02566».internalRangeJacobian`,
  `Papers.«arxiv-2607.02566».hasFDerivAt_pairDist`: exact Fréchet Jacobian of lunar-local
  pairwise distances.
* `Papers.«arxiv-2607.02566».linearIndependent_rigidGen`,
  `Papers.«arxiv-2607.02566».internalRangeJacobian_mulVec_rigidGen`,
  `Papers.«arxiv-2607.02566».ker_internalRangeFisher_eq_span_rigidGen`,
  `Papers.«arxiv-2607.02566».finrank_ker_internalRangeFisher`,
  `Papers.«arxiv-2607.02566».rigidityGroup_complete_of_affineSpan_eq_top`,
  `Papers.«arxiv-2607.02566».continuous_rigidityPath_mem_SO3`: Theorem 1 (`\label{thm:rigid}`):
  linear independence under non-collinearity, kernel membership, 6D infinitesimal completeness
  via `EuclideanGeometry.isInfinitesimallyRigid_top_of_affineSpan_eq_top`, and global $O(3)$ /
  continuous $SO(3)$ rigid-body completeness.
* `Papers.«arxiv-2607.02566».commonClockShift_mem_ker`,
  `Papers.«arxiv-2607.02566».ker_syncedJoint_purely_positional`,
  `Papers.«arxiv-2607.02566».sparse_three_sat_pseudorange_coupling`: clock-difference null
  space, clock-sync closure (`§3.2`), and $K = 3$ pseudorange coupling (`§4.3`).

## Source correspondence

* `sections/02-methodology.tex`, §2.1: `ClusterIdx`, `PosCoord`, `StateCoord`,
  `card_stateCoord`, `PairIdx`.
* `sections/02b-theory.tex`, Theorem 1 (`\label{thm:rigid}`): `clusterCentroid`, `rigidGen`,
  `linearIndependent_rigidGen`, `internalRangeJacobian_mulVec_rigidGen`,
  `ker_internalRangeFisher_eq_span_rigidGen`, `finrank_ker_internalRangeFisher`,
  `rigidityGroup_complete_of_affineSpan_eq_top`, `continuous_rigidityPath_mem_SO3`.
* `sections/02b-theory.tex`, §3.2 (clock-sync reduction) and `sections/04-results.tex`, §4.3:
  `commonClockShift`, `pseudorange_row_dot_commonClockShift`, `ker_syncedJoint_purely_positional`,
  `sparse_three_sat_pseudorange_nullity`, `sparse_three_sat_pseudorange_coupling`.
-/

@[expose] public section

noncomputable section

open Matrix EuclideanGeometry
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2607_02566

/-! ### 1. Euclidean 3D Cross Product and Cluster State Coordinates -/

section CrossAndCluster

/-- Linear equivalence `(Fin 3 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)`. -/
def vec3ToEucl : (Fin 3 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm

/-- Definitional unfolding of `vec3ToEucl`. -/
theorem vec3ToEucl_def : vec3ToEucl = (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm := rfl

@[simp, grind =]
theorem vec3ToEucl_apply (v : Fin 3 → ℝ) (i : Fin 3) : vec3ToEucl v i = v i := rfl

@[simp, grind =]
theorem ofLp_vec3ToEucl (v : Fin 3 → ℝ) : (vec3ToEucl v).ofLp = v := rfl

@[simp, grind =]
theorem vec3ToEucl_ofLp (x : EuclideanSpace ℝ (Fin 3)) : vec3ToEucl x.ofLp = x := rfl

/-- Cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def crossVec (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3ToEucl (u.ofLp ⨯₃ v.ofLp)

/-- Definitional unfolding of `crossVec`. -/
theorem crossVec_def (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec u v = vec3ToEucl (u.ofLp ⨯₃ v.ofLp) := rfl

@[simp, grind =]
theorem ofLp_crossVec (u v : EuclideanSpace ℝ (Fin 3)) :
    (crossVec u v).ofLp = u.ofLp ⨯₃ v.ofLp := rfl

/-- Right additivity of `crossVec`. -/
lemma crossVec_add_right (ω u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec ω (u + v) = crossVec ω u + crossVec ω v := by
  ext i
  fin_cases i <;> simp [crossVec_def, cross_apply] <;> ring

/-- Right subtraction linearity of `crossVec`. -/
lemma crossVec_sub_right (ω u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec ω (u - v) = crossVec ω u - crossVec ω v := by
  ext i
  fin_cases i <;> simp [crossVec_def, cross_apply] <;> ring

/-- Right scalar homogeneity of `crossVec`. -/
lemma crossVec_smul_right (ω : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    crossVec ω (c • u) = c • crossVec ω u := by
  ext i
  fin_cases i <;> simp [crossVec_def, cross_apply]

/-- Left additivity of `crossVec`. -/
lemma crossVec_add_left (ω₁ ω₂ u : EuclideanSpace ℝ (Fin 3)) :
    crossVec (ω₁ + ω₂) u = crossVec ω₁ u + crossVec ω₂ u := by
  ext i
  fin_cases i <;> simp [crossVec_def, cross_apply]

/-- Left scalar homogeneity of `crossVec`. -/
lemma crossVec_smul_left (c : ℝ) (ω u : EuclideanSpace ℝ (Fin 3)) :
    crossVec (c • ω) u = c • crossVec ω u := by
  ext i
  fin_cases i <;> simp [crossVec_def, cross_apply]

/-- Left zero annihilation of `crossVec`. -/
lemma crossVec_zero_left (u : EuclideanSpace ℝ (Fin 3)) : crossVec 0 u = 0 := by
  ext i; simp [crossVec_def, crossProduct]

/-- Orthogonality of `u` and `crossVec ω u`. -/
@[simp]
lemma inner_crossVec_self_right (ω u : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, crossVec ω u⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_crossVec, dotProduct_comm]
  exact dot_cross_self ω.ofLp u.ofLp

/-- Skew-symmetry identity `⟪crossVec ω u, v⟫_ℝ + ⟪u, crossVec ω v⟫_ℝ = 0`. -/
lemma inner_crossVec_skew (ω u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossVec ω u, v⟫_ℝ + ⟪u, crossVec ω v⟫_ℝ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_crossVec, dotProduct,
    Fin.sum_univ_three, cross_apply]
  have hc (a b : Fin 3 → ℝ) :
      (![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] : Fin 3 → ℝ) 0 =
        a 1 * b 2 - a 2 * b 1 ∧
      (![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] : Fin 3 → ℝ) 1 =
        a 2 * b 0 - a 0 * b 2 ∧
      (![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] : Fin 3 → ℝ) 2 =
        a 0 * b 1 - a 1 * b 0 := ⟨rfl, rfl, rfl⟩
  rw [(hc ω.ofLp u.ofLp).1, (hc ω.ofLp u.ofLp).2.1, (hc ω.ofLp u.ofLp).2.2,
    (hc ω.ofLp v.ofLp).1, (hc ω.ofLp v.ofLp).2.1, (hc ω.ofLp v.ofLp).2.2]
  ring

/-- Linear map `x ↦ crossVec ω x` on `EuclideanSpace ℝ (Fin 3)`. -/
def crossVecLM (ω : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := crossVec ω
  map_add' := crossVec_add_right ω
  map_smul' := crossVec_smul_right ω

@[simp, grind =]
theorem crossVecLM_apply (ω x : EuclideanSpace ℝ (Fin 3)) :
    crossVecLM ω x = crossVec ω x := rfl

/-- The linear map `crossVecLM ω` is skew-symmetric. -/
lemma isSkewSymmetric_crossVecLM (ω : EuclideanSpace ℝ (Fin 3)) :
    IsSkewSymmetricLinearMap (crossVecLM ω) := fun u v ↦ by
  simpa only [crossVecLM_apply] using inner_crossVec_skew ω u v

/-- Every skew-symmetric linear operator on `EuclideanSpace ℝ (Fin 3)` is uniquely `crossVec ω`. -/
theorem existsUnique_crossVec_of_isSkewSymmetric
    {A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : IsSkewSymmetricLinearMap A) :
    ∃! ω : EuclideanSpace ℝ (Fin 3), ∀ x : EuclideanSpace ℝ (Fin 3), A x = crossVec ω x := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M := LinearMap.toMatrix b b A
  have hM : M ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) :=
    (toMatrix_mem_skewAdjoint_iff A).mp hA
  have hMT : Mᵀ = -M := by
    rwa [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hM
  let ω : EuclideanSpace ℝ (Fin 3) := !₂[M 2 1, M 0 2, M 1 0]
  have hM_eq : M = TauCeti.crossProductMatrix ℝ ω.ofLp := by
    rw [TauCeti.crossProductMatrix_apply]
    ext i j
    have hij := congr_fun (congr_fun hMT i) j
    rw [Matrix.transpose_apply, Matrix.neg_apply] at hij
    fin_cases i <;> fin_cases j <;> simp [ω] at hij ⊢ <;> linarith
  have hA_eq : ∀ x, A x = crossVec ω x := by
    intro x
    ext i
    have hmul : (M *ᵥ x.ofLp) i = (A x).ofLp i := by
      have hrep := LinearMap.toMatrix_mulVec_repr b b A x
      have hbe (z : EuclideanSpace ℝ (Fin 3)) : ⇑(b.repr z) = z.ofLp := by
        ext k; simp [b, EuclideanSpace.basisFun_repr]
      rw [hbe x, hbe (A x)] at hrep
      exact congr_fun hrep i
    rw [← hmul, hM_eq, TauCeti.crossProductMatrix_mulVec]
    rfl
  refine ⟨ω, hA_eq, fun ω' hω' ↦ ?_⟩
  ext i
  have he0 := (hω' !₂[1, 0, 0]).symm.trans (hA_eq !₂[1, 0, 0])
  have he1 := (hω' !₂[0, 1, 0]).symm.trans (hA_eq !₂[0, 1, 0])
  have he2 := (hω' !₂[0, 0, 1]).symm.trans (hA_eq !₂[0, 0, 1])
  fin_cases i
  · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) he1
    simpa [crossVec_def, cross_apply] using h2
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) he2
    simpa [crossVec_def, cross_apply] using h0
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) he0
    simpa [crossVec_def, cross_apply] using h1

/-- Cluster vertex index for `1` lunar surface station and `K` lunar satellites. -/
abbrev ClusterIdx (K : ℕ) : Type := Unit ⊕ Fin K

/-- The lunar surface station index. -/
def stationIdx {K : ℕ} : ClusterIdx K := Sum.inl ()

/-- The `k`-th lunar satellite index. -/
def satIdx {K : ℕ} (k : Fin K) : ClusterIdx K := Sum.inr k

/-- A 3-D spatial configuration of the lunar cluster. -/
abbrev ClusterPos (K : ℕ) : Type := ClusterIdx K → EuclideanSpace ℝ (Fin 3)

/-- Positional coordinate index `(q, a)` of dimension `3 * (K + 1)`. -/
abbrev PosCoord (K : ℕ) : Type := ClusterIdx K × Fin 3

/-- Full estimation state coordinate index: positional corrections (`3 + 3K`) plus clock
offsets (`1 + K`), total dimension `4 * (K + 1)`. -/
abbrev StateCoord (K : ℕ) : Type := PosCoord K ⊕ ClusterIdx K

/-- The full joint state dimension is `4 * (K + 1)` (`16` for `K = 3`, `28` for `K = 6`). -/
theorem card_stateCoord (K : ℕ) : Fintype.card (StateCoord K) = 4 * (K + 1) := by
  simp [StateCoord, PosCoord, ClusterIdx]
  ring

/-- Lunar-local range index: `K` station-to-satellite ranges plus `K.choose 2`
inter-satellite (ISL) ranges. -/
abbrev PairIdx (K : ℕ) : Type := Fin K ⊕ {e : Fin K × Fin K // e.1 < e.2}

/-- Ordered endpoint pair `(a, b)` for each lunar-local range `e : PairIdx K`. -/
def pairEndpoints {K : ℕ} : PairIdx K → ClusterIdx K × ClusterIdx K
  | Sum.inl k => (stationIdx, satIdx k)
  | Sum.inr e => (satIdx e.1.1, satIdx e.1.2)

@[simp, grind =]
theorem pairEndpoints_inl {K : ℕ} (k : Fin K) :
    pairEndpoints (Sum.inl k : PairIdx K) = (stationIdx, satIdx k) := rfl

@[simp, grind =]
theorem pairEndpoints_inr {K : ℕ} (e : {e : Fin K × Fin K // e.1 < e.2}) :
    pairEndpoints (Sum.inr e : PairIdx K) = (satIdx e.1.1, satIdx e.1.2) := rfl

/-- Distinctness of endpoints of any lunar-local range. -/
lemma pairEndpoints_ne {K : ℕ} (e : PairIdx K) :
    (pairEndpoints e).1 ≠ (pairEndpoints e).2 := by
  rcases e with k | ⟨⟨i, j⟩, hij⟩
  · simp [stationIdx, satIdx]
  · simp only [pairEndpoints_inr, ne_eq, satIdx, Sum.inr.injEq]
    exact hij.ne

/-- Every distinct pair `(a, b)` of cluster points is covered (up to orientation) by `PairIdx K`. -/
lemma exists_pairIdx_endpoints {K : ℕ} {a b : ClusterIdx K} (hab : a ≠ b) :
    ∃ e : PairIdx K, pairEndpoints e = (a, b) ∨ pairEndpoints e = (b, a) := by
  rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
  · exact (hab rfl).elim
  · exact ⟨Sum.inl j, Or.inl rfl⟩
  · exact ⟨Sum.inl i, Or.inr rfl⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact ⟨Sum.inr ⟨(i, j), hij⟩, Or.inl rfl⟩
    · exact (hab rfl).elim
    · exact ⟨Sum.inr ⟨(j, i), hji⟩, Or.inr rfl⟩

/-- Linear equivalence flattening `ClusterPos K` into coordinate vectors `PosCoord K → ℝ`. -/
def posFlatEquiv (K : ℕ) : ClusterPos K ≃ₗ[ℝ] (PosCoord K → ℝ) where
  toFun u ca := u ca.1 ca.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v q := vec3ToEucl (fun a ↦ v (q, a))
  left_inv u := by ext q a; rfl
  right_inv v := by ext ⟨q, a⟩; rfl

@[simp, grind =]
theorem posFlatEquiv_apply {K : ℕ} (u : ClusterPos K) (q : ClusterIdx K) (a : Fin 3) :
    posFlatEquiv K u (q, a) = u q a := rfl

@[simp, grind =]
theorem posFlatEquiv_symm_apply {K : ℕ} (v : PosCoord K → ℝ) (q : ClusterIdx K) (a : Fin 3) :
    (posFlatEquiv K).symm v q a = v (q, a) := rfl

/-- Flattened dot product equals the sum of vertexwise inner products. -/
lemma dotProduct_posFlatEquiv {K : ℕ} (u v : ClusterPos K) :
    posFlatEquiv K u ⬝ᵥ posFlatEquiv K v = ∑ q : ClusterIdx K, ⟪u q, v q⟫_ℝ := by
  simp only [dotProduct, Fintype.sum_prod_type, posFlatEquiv_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

end CrossAndCluster

/-! ### 2. Rigid-Body Generators and Internal Datum Defect -/

section TheoremRigid

variable {K : ℕ}

/-- Cluster centroid `r̄ = (K + 1)⁻¹ • ∑ q, p q`. -/
def clusterCentroid (p : ClusterPos K) : EuclideanSpace ℝ (Fin 3) :=
  ((K + 1 : ℝ)⁻¹) • ∑ q : ClusterIdx K, p q

/-- Definitional unfolding of `clusterCentroid`. -/
theorem clusterCentroid_def (p : ClusterPos K) :
    clusterCentroid p = ((K + 1 : ℝ)⁻¹) • ∑ q : ClusterIdx K, p q := rfl

/-- The sum of centered cluster vectors `p q - clusterCentroid p` vanishes. -/
theorem sum_sub_clusterCentroid (p : ClusterPos K) :
    ∑ q : ClusterIdx K, (p q - clusterCentroid p) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    show Fintype.card (ClusterIdx K) = K + 1 by simp [ClusterIdx]; ring,
    clusterCentroid_def, ← Nat.cast_smul_eq_nsmul ℝ (K + 1), smul_smul, Nat.cast_add, Nat.cast_one]
  have hne : (K + 1 : ℝ) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hne, one_smul, sub_self]

/-- Unit translation generator along standard coordinate axis `a : Fin 3`. -/
def transGen (K : ℕ) (a : Fin 3) : ClusterPos K :=
  fun _ ↦ EuclideanSpace.basisFun (Fin 3) ℝ a

/-- Definitional unfolding of `transGen`. -/
theorem transGen_def (K : ℕ) (a : Fin 3) :
    transGen K a = fun _ ↦ EuclideanSpace.basisFun (Fin 3) ℝ a := rfl

@[simp, grind =]
theorem transGen_apply (K : ℕ) (a : Fin 3) (q : ClusterIdx K) :
    transGen K a q = EuclideanSpace.basisFun (Fin 3) ℝ a := rfl

/-- Infinitesimal rotation generator `q ↦ e_a × (p q - clusterCentroid p)` about the cluster
centroid. -/
def rotGen (p : ClusterPos K) (a : Fin 3) : ClusterPos K :=
  fun q ↦ crossVec (EuclideanSpace.basisFun (Fin 3) ℝ a) (p q - clusterCentroid p)

/-- Definitional unfolding of `rotGen`. -/
theorem rotGen_def (p : ClusterPos K) (a : Fin 3) :
    rotGen p a =
      fun q ↦ crossVec (EuclideanSpace.basisFun (Fin 3) ℝ a) (p q - clusterCentroid p) := rfl

@[simp, grind =]
theorem rotGen_apply (p : ClusterPos K) (a : Fin 3) (q : ClusterIdx K) :
    rotGen p a q = crossVec (EuclideanSpace.basisFun (Fin 3) ℝ a) (p q - clusterCentroid p) := rfl

/-- The six rigid-body generators `g₁, ..., g₆ : Fin 6 → ClusterPos K`: three translations
followed by three centroid-centered infinitesimal rotations. -/
def rigidGen (p : ClusterPos K) (m : Fin 6) : ClusterPos K :=
  Sum.elim (transGen K) (rotGen p) ((finSumFinEquiv (m := 3) (n := 3)).symm m)

/-- Definitional unfolding of `rigidGen`. -/
theorem rigidGen_def (p : ClusterPos K) (m : Fin 6) :
    rigidGen p m =
      Sum.elim (transGen K) (rotGen p) ((finSumFinEquiv (m := 3) (n := 3)).symm m) := rfl

/-- Every rigid-body generator belongs to `EuclideanGeometry.trivialFlexSubmodule p`. -/
lemma rigidGen_mem_trivialFlexSubmodule (p : ClusterPos K) (m : Fin 6) :
    rigidGen p m ∈ trivialFlexSubmodule p := by
  rw [rigidGen_def, mem_trivialFlexSubmodule_iff]
  rcases h : (finSumFinEquiv (m := 3) (n := 3)).symm m with a | a
  · refine ⟨fun _ ↦ EuclideanSpace.basisFun (Fin 3) ℝ a, fun x y ↦ ?_, rfl⟩
    simp
  · refine ⟨fun x ↦ crossVec (EuclideanSpace.basisFun (Fin 3) ℝ a) (x - clusterCentroid p),
      fun x y ↦ ?_, rfl⟩
    have hsub : crossVec (EuclideanSpace.basisFun (Fin 3) ℝ a) (x - clusterCentroid p) -
        crossVec (EuclideanSpace.basisFun (Fin 3) ℝ a) (y - clusterCentroid p) =
        crossVec (EuclideanSpace.basisFun (Fin 3) ℝ a) (x - y) := by
      rw [← crossVec_sub_right]
      congr 1
      abel
    rw [hsub, real_inner_comm]
    exact inner_crossVec_self_right _ _

/-- The six rigid-body generators span `EuclideanGeometry.trivialFlexSubmodule p`. -/
theorem span_rigidGen_eq_trivialFlexSubmodule (p : ClusterPos K) :
    Submodule.span ℝ (Set.range (rigidGen p)) = trivialFlexSubmodule p := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨m, rfl⟩
    exact rigidGen_mem_trivialFlexSubmodule p m
  · rintro u ⟨v, hv, rfl⟩
    obtain ⟨⟨⟨A, hA⟩, b⟩, hAb, -⟩ := isInfinitesimalRigidMotion_iff_existsUnique.mp hv
    obtain ⟨ω, hω, -⟩ := existsUnique_crossVec_of_isSkewSymmetric hA
    let t : EuclideanSpace ℝ (Fin 3) := b + crossVec ω (clusterCentroid p)
    have hv_eq : ∀ q, v (p q) = t + crossVec ω (p q - clusterCentroid p) := fun q ↦ by
      rw [hAb (p q), hω (p q)]
      dsimp only [t]
      rw [crossVec_sub_right]
      abel
    let bFun := EuclideanSpace.basisFun (Fin 3) ℝ
    have h_repr (z : EuclideanSpace ℝ (Fin 3)) : z = ∑ a : Fin 3, z a • bFun a := by
      ext c
      fin_cases c <;> simp [bFun, Fin.sum_univ_three, EuclideanSpace.basisFun_apply]
    have ht_exp : t = ∑ a : Fin 3, t a • bFun a := h_repr t
    have hω_exp : ω = ∑ a : Fin 3, ω a • bFun a := h_repr ω
    have hv_sum : (v ∘ p) =
        (∑ a : Fin 3, t a • transGen K a) + (∑ a : Fin 3, ω a • rotGen p a) := by
      ext q c
      have htrans_q : (∑ a : Fin 3, (t a • transGen K a) q) = t := by
        have h : (∑ a : Fin 3, (t a • transGen K a) q) = ∑ a : Fin 3, t a • bFun a := by
          refine Finset.sum_congr rfl fun a _ ↦ rfl
        rw [h, ← ht_exp]
      have hrot_q : (∑ a : Fin 3, (ω a • rotGen p a) q) = crossVec ω (p q - clusterCentroid p) := by
        have hsum_c : ∀ x : EuclideanSpace ℝ (Fin 3),
            crossVec (∑ a : Fin 3, ω a • bFun a) x = ∑ a : Fin 3, ω a • crossVec (bFun a) x := by
          intro x
          simp only [Fin.sum_univ_three, crossVec_add_left, crossVec_smul_left]
        rw [← hω_exp] at hsum_c
        have h : (∑ a : Fin 3, (ω a • rotGen p a) q) =
            ∑ a : Fin 3, ω a • crossVec (bFun a) (p q - clusterCentroid p) :=
          Finset.sum_congr rfl fun a _ ↦ rfl
        rw [h, ← hsum_c]
      have hq_eq : v (p q) =
          (∑ a : Fin 3, (t a • transGen K a) q) + (∑ a : Fin 3, (ω a • rotGen p a) q) := by
        rw [htrans_q, hrot_q, hv_eq q]
      have hq_c := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z c) hq_eq
      simpa only [Function.comp_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul] using hq_c
    change (v ∘ p) ∈ Submodule.span ℝ (Set.range (rigidGen p))
    rw [hv_sum]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_)
    · refine Submodule.subset_span ⟨finSumFinEquiv (m := 3) (n := 3) (Sum.inl a), ?_⟩
      simp [rigidGen_def]
    · refine Submodule.subset_span ⟨finSumFinEquiv (m := 3) (n := 3) (Sum.inr a), ?_⟩
      simp [rigidGen_def]

/-- **Linear independence of rigid-body generators**: for any non-collinear lunar cluster
(`1 < finrank (affineSpan ℝ (Set.range p)).direction`), the six rigid-body generators
`rigidGen p` are linearly independent over `ℝ`. -/
theorem linearIndependent_rigidGen (p : ClusterPos K)
    (hnoncol : 1 < Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction) :
    LinearIndependent ℝ (rigidGen p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let e33 := finSumFinEquiv (m := 3) (n := 3)
  let t : EuclideanSpace ℝ (Fin 3) :=
    ∑ a : Fin 3, c (e33 (Sum.inl a)) • EuclideanSpace.basisFun (Fin 3) ℝ a
  let ω : EuclideanSpace ℝ (Fin 3) :=
    ∑ a : Fin 3, c (e33 (Sum.inr a)) • EuclideanSpace.basisFun (Fin 3) ℝ a
  have hsum_q : ∀ q : ClusterIdx K, t + crossVec ω (p q - clusterCentroid p) = 0 := fun q ↦ by
    have hq := congrFun hc q
    rw [Finset.sum_apply, Pi.zero_apply] at hq
    have hsplit : ∑ i : Fin 6, (c i • rigidGen p i) q =
        (∑ a : Fin 3, c (e33 (Sum.inl a)) • transGen K a q) +
        (∑ a : Fin 3, c (e33 (Sum.inr a)) • rotGen p a q) := by
      rw [← Equiv.sum_comp e33, Fintype.sum_sum_type]
      simp [e33, rigidGen_def]
    have ht_eq : (∑ a : Fin 3, c (e33 (Sum.inl a)) • transGen K a q) = t := rfl
    have hω_eq : (∑ a : Fin 3, c (e33 (Sum.inr a)) • rotGen p a q) =
        crossVec ω (p q - clusterCentroid p) := by
      dsimp only [ω]
      simp only [Fin.sum_univ_three, crossVec_add_left, crossVec_smul_left, rotGen_apply]
    rwa [hsplit, ht_eq, hω_eq] at hq
  have ht_zero : t = 0 := by
    have htot : ∑ q : ClusterIdx K, (t + crossVec ω (p q - clusterCentroid p)) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ hsum_q q
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      show Fintype.card (ClusterIdx K) = K + 1 by simp [ClusterIdx]; ring] at htot
    have hrot_sum : ∑ q : ClusterIdx K, crossVec ω (p q - clusterCentroid p) = 0 := by
      have hlin : (fun x ↦ crossVec ω x) = crossVecLM ω := rfl
      simp_rw [hlin, ← map_sum, sum_sub_clusterCentroid, map_zero]
    rw [hrot_sum, add_zero, ← Nat.cast_smul_eq_nsmul ℝ (K + 1)] at htot
    exact (smul_eq_zero.mp htot).resolve_left (by positivity)
  have hcross_zero : ∀ q : ClusterIdx K, crossVec ω (p q - clusterCentroid p) = 0 := fun q ↦ by
    simpa [ht_zero] using hsum_q q
  have hω_zero : ω = 0 := by
    by_contra hωne
    have hdir_le : (affineSpan ℝ (Set.range p)).direction ≤ Submodule.span ℝ {ω} := by
      rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ p stationIdx]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨q, rfl⟩
      have hc_diff : crossVec ω (p q - p stationIdx) = 0 := by
        have hsub : p q - p stationIdx =
            (p q - clusterCentroid p) - (p stationIdx - clusterCentroid p) := by abel
        rw [hsub, crossVec_sub_right, hcross_zero q, hcross_zero stationIdx, sub_zero]
      have hnotli : ¬ LinearIndependent ℝ ![ω.ofLp, (p q - p stationIdx).ofLp] := by
        rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
        exact congrArg WithLp.ofLp hc_diff
      rw [Fintype.linearIndependent_iff, not_forall] at hnotli
      obtain ⟨d, hd⟩ := hnotli
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, not_imp] at hd
      have hd1 : d 1 ≠ 0 := by
        intro hd10
        have hd0 : d 0 • ω.ofLp = 0 := by simpa [hd10] using hd.1
        rcases smul_eq_zero.mp hd0 with h0 | hω0
        · exact hd.2 (Fin.forall_fin_two.mpr ⟨h0, hd10⟩)
        · exact hωne (by ext i; exact congrFun hω0 i)
      have hcomb : (p q - p stationIdx) = (-(d 0 / d 1)) • ω := by
        ext i
        have hi := congrFun hd.1 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          WithLp.ofLp_smul] at hi ⊢
        field_simp [hd1]
        linarith
      change p q - p stationIdx ∈ Submodule.span ℝ {ω}
      rw [hcomb]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ω))
    have hfin := Submodule.finrank_mono hdir_le
    have hspan_eq : Module.finrank ℝ (Submodule.span ℝ {ω}) = 1 := finrank_span_singleton hωne
    omega
  have hc_inl : ∀ a : Fin 3, c (e33 (Sum.inl a)) = 0 := fun a ↦ by
    have ht' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v a) ht_zero
    simpa [t, Finset.sum_apply, EuclideanSpace.basisFun_apply, Pi.single_apply] using ht'
  have hc_inr : ∀ a : Fin 3, c (e33 (Sum.inr a)) = 0 := fun a ↦ by
    have hω' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v a) hω_zero
    simpa [ω, Finset.sum_apply, EuclideanSpace.basisFun_apply, Pi.single_apply] using hω'
  intro m
  rcases h : e33.symm m with a | a
  · have hm : m = e33 (Sum.inl a) := (Equiv.symm_apply_eq _).mp h
    rw [hm]; exact hc_inl a
  · have hm : m = e33 (Sum.inr a) := (Equiv.symm_apply_eq _).mp h
    rw [hm]; exact hc_inr a

/-- Unit direction vector `(‖x - y‖⁻¹) • (x - y)` (used for range Fréchet gradients). -/
def unitDir (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖x - y‖⁻¹) • (x - y)

/-- Definitional unfolding of `unitDir`. -/
theorem unitDir_def (x y : EuclideanSpace ℝ (Fin 3)) :
    unitDir x y = (‖x - y‖⁻¹) • (x - y) := rfl

@[simp, grind =]
theorem unitDir_apply (x y : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    unitDir x y a = ‖x - y‖⁻¹ * (x a - y a) := rfl

/-- Exact lunar-local range Jacobian `H_int : Matrix (PairIdx K) (PosCoord K) ℝ`, whose row `e`
for endpoints `(a, b)` is the Fréchet gradient of `q ↦ ‖q a - q b‖` at `p`. -/
def internalRangeJacobian (p : ClusterPos K) : Matrix (PairIdx K) (PosCoord K) ℝ :=
  fun e qa ↦
    let a := (pairEndpoints e).1
    let b := (pairEndpoints e).2
    let u := unitDir (p a) (p b)
    (if qa.1 = a then u qa.2 else 0) - (if qa.1 = b then u qa.2 else 0)

/-- Definitional unfolding of `internalRangeJacobian`. -/
theorem internalRangeJacobian_def (p : ClusterPos K) :
    internalRangeJacobian p = fun e qa ↦
      let a := (pairEndpoints e).1
      let b := (pairEndpoints e).2
      let u := unitDir (p a) (p b)
      (if qa.1 = a then u qa.2 else 0) - (if qa.1 = b then u qa.2 else 0) := rfl

/-- Action of `internalRangeJacobian p` on a velocity assignment `u` equals the normalized inner
product `⟪unitDir (p a) (p b), u a - u b⟫_ℝ`. -/
@[simp, grind =]
theorem internalRangeJacobian_mulVec (p u : ClusterPos K) (e : PairIdx K) :
    (internalRangeJacobian p *ᵥ posFlatEquiv K u) e =
      ⟪unitDir (p (pairEndpoints e).1) (p (pairEndpoints e).2),
        u (pairEndpoints e).1 - u (pairEndpoints e).2⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hterm (q : ClusterIdx K) :
      (∑ c : Fin 3, internalRangeJacobian p e (q, c) * posFlatEquiv K u (q, c)) =
        (if q = (pairEndpoints e).1 then
          ⟪unitDir (p (pairEndpoints e).1) (p (pairEndpoints e).2), u q⟫_ℝ else 0) -
        (if q = (pairEndpoints e).2 then
          ⟪unitDir (p (pairEndpoints e).1) (p (pairEndpoints e).2), u q⟫_ℝ else 0) := by
    simp only [internalRangeJacobian_def, posFlatEquiv_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1 <;> split_ifs with hq <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← inner_sub_right]

/-- Exact Fréchet derivative of the Euclidean range `q ↦ ‖q a - q b‖` at `p` whenever
`p a ≠ p b`. -/
theorem hasFDerivAt_pairDist (p : ClusterPos K) (e : PairIdx K)
    (hne : p (pairEndpoints e).1 ≠ p (pairEndpoints e).2) :
    HasFDerivAt (fun q : ClusterPos K ↦ ‖q (pairEndpoints e).1 - q (pairEndpoints e).2‖)
      ((LinearMap.toContinuousLinearMap
        ((LinearMap.proj e).comp
          ((internalRangeJacobian p).mulVecLin.comp (posFlatEquiv K).toLinearMap))) :
          ClusterPos K →L[ℝ] ℝ) p := by
  let a := (pairEndpoints e).1
  let b := (pairEndpoints e).2
  have hdiff : HasFDerivAt (fun q : ClusterPos K ↦ q a - q b)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ClusterIdx K ↦
          EuclideanSpace ℝ (Fin 3)) a -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ClusterIdx K ↦
          EuclideanSpace ℝ (Fin 3)) b) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ClusterIdx K ↦
        EuclideanSpace ℝ (Fin 3)) a -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ClusterIdx K ↦
        EuclideanSpace ℝ (Fin 3)) b).hasFDerivAt
  have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖)
      (‖p a - p b‖⁻¹ • innerSL ℝ (p a - p b)) (p a - p b) :=
    TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hne)
  refine (hnorm.comp p hdiff).congr_fderiv ?_
  ext u
  have hlhs : ((‖p a - p b‖⁻¹ • innerSL ℝ (p a - p b)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ EuclideanSpace ℝ (Fin 3)) a -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ EuclideanSpace ℝ (Fin 3)) b)) u =
      ⟪unitDir (p a) (p b), u a - u b⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, unitDir_def,
      real_inner_smul_left]
  have hrhs : (LinearMap.toContinuousLinearMap
      ((LinearMap.proj e).comp
        ((internalRangeJacobian p).mulVecLin.comp (posFlatEquiv K).toLinearMap))) u =
      (internalRangeJacobian p *ᵥ posFlatEquiv K u) e := rfl
  rw [hlhs, hrhs, internalRangeJacobian_mulVec]

/-- **Kernel membership of rigid-body generators**: all six rigid-body generators annihilate the
lunar-local range Jacobian (`H_int g_m = 0`), hence lie in `ker (internalRangeFisher p w)`. -/
theorem internalRangeJacobian_mulVec_rigidGen (p : ClusterPos K) (m : Fin 6) :
    internalRangeJacobian p *ᵥ posFlatEquiv K (rigidGen p m) = 0 := by
  ext e
  rw [Pi.zero_apply, internalRangeJacobian_mulVec]
  have hflex := rigidGen_mem_trivialFlexSubmodule p m
  have hker := trivialFlexSubmodule_le_ker_asimowRothRigidityMap ⊤ p hflex
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hker
  have hpair : ⟪p (pairEndpoints e).1 - p (pairEndpoints e).2,
      rigidGen p m (pairEndpoints e).1 - rigidGen p m (pairEndpoints e).2⟫_ℝ = 0 :=
    hker _ _ (pairEndpoints_ne e)
  rw [unitDir_def, real_inner_smul_left, hpair, mul_zero]

/-- Fisher information matrix `M_int = H_intᵀ W H_int` of the lunar-local range observables. -/
def internalRangeFisher (p : ClusterPos K) (w : PairIdx K → ℝ) :
    Matrix (PosCoord K) (PosCoord K) ℝ :=
  fisherMatrix (internalRangeJacobian p) w

/-- Definitional unfolding of `internalRangeFisher`. -/
theorem internalRangeFisher_def (p : ClusterPos K) (w : PairIdx K → ℝ) :
    internalRangeFisher p w = fisherMatrix (internalRangeJacobian p) w := rfl

/-- The six rigid-body generators span a subspace inside `ker (internalRangeFisher p w)`. -/
theorem span_rigidGen_le_ker_internalRangeFisher (p : ClusterPos K) (w : PairIdx K → ℝ) :
    Submodule.span ℝ (Set.range (posFlatEquiv K ∘ rigidGen p)) ≤
      LinearMap.ker (internalRangeFisher p w).mulVecLin := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, rfl⟩
  change (internalRangeFisher p w).mulVecLin ((posFlatEquiv K ∘ rigidGen p) m) = 0
  rw [mulVecLin_apply, internalRangeFisher_def, fisherMatrix_def,
    Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, Function.comp_apply,
    internalRangeJacobian_mulVec_rigidGen, mulVec_zero, mulVec_zero]

/-- **Complete 6-D positional datum defect**: for a non-degenerate lunar cluster
(`affineSpan ℝ (Set.range p) = ⊤` and pairwise distinct positions) and positive weights
`∀ e, 0 < w e`, `ker M_int` coincides with the 6-dimensional span of `rigidGen p`, so
`finrank (ker M_int) = 6`. -/
theorem ker_internalRangeFisher_eq_span_rigidGen (p : ClusterPos K)
    (hp : affineSpan ℝ (Set.range p) = ⊤) (hdist : Pairwise fun a b ↦ p a ≠ p b)
    {w : PairIdx K → ℝ} (hw : ∀ e, 0 < w e) :
    LinearMap.ker (internalRangeFisher p w).mulVecLin =
      Submodule.span ℝ (Set.range (posFlatEquiv K ∘ rigidGen p)) := by
  refine le_antisymm ?_ (span_rigidGen_le_ker_internalRangeFisher p w)
  intro v hv
  rw [LinearMap.mem_ker, mulVecLin_apply, internalRangeFisher_def,
    fisherMatrix_mulVec_eq_zero_iff (internalRangeJacobian p) hw] at hv
  let u : ClusterPos K := (posFlatEquiv K).symm v
  have hv_eq : posFlatEquiv K u = v := (posFlatEquiv K).apply_symm_apply v
  have hflex : u ∈ infinitesimalFlexSubmodule (⊤ : SimpleGraph (ClusterIdx K)) p := by
    rw [mem_infinitesimalFlexSubmodule_iff]
    intro a b hab
    obtain ⟨e, he | he⟩ := exists_pairIdx_endpoints hab
    · have hrow := congrFun hv e
      rw [← hv_eq, internalRangeJacobian_mulVec, he, Pi.zero_apply] at hrow
      dsimp only at hrow
      have hne : ‖p a - p b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hdist hab))
      rw [unitDir_def, real_inner_smul_left, mul_eq_zero] at hrow
      exact hrow.resolve_left (inv_ne_zero hne)
    · have hrow := congrFun hv e
      rw [← hv_eq, internalRangeJacobian_mulVec, he, Pi.zero_apply] at hrow
      dsimp only at hrow
      have hne : ‖p b - p a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hdist hab.symm))
      rw [unitDir_def, real_inner_smul_left, mul_eq_zero] at hrow
      have hrev := hrow.resolve_left (inv_ne_zero hne)
      rw [show p a - p b = -(p b - p a) by abel, show u a - u b = -(u b - u a) by abel,
        inner_neg_left, inner_neg_right, neg_neg]
      exact hrev
  have hrig : IsInfinitesimallyRigid (⊤ : SimpleGraph (ClusterIdx K)) p :=
    isInfinitesimallyRigid_top_of_affineSpan_eq_top p hp
  have hutriv : u ∈ trivialFlexSubmodule p := (isInfinitesimallyRigid_iff.mp hrig) ▸ hflex
  rw [← span_rigidGen_eq_trivialFlexSubmodule] at hutriv
  have himg := Submodule.mem_map_of_mem (f := (posFlatEquiv K).toLinearMap) hutriv
  rw [Submodule.map_span, ← Set.range_comp] at himg
  simpa only [LinearEquiv.coe_toLinearMap, hv_eq] using himg

/-- Exact dimension `6` of the internal Fisher kernel for a non-degenerate lunar cluster. -/
theorem finrank_ker_internalRangeFisher (p : ClusterPos K)
    (hp : affineSpan ℝ (Set.range p) = ⊤) (hdist : Pairwise fun a b ↦ p a ≠ p b)
    {w : PairIdx K → ℝ} (hw : ∀ e, 0 < w e) :
    Module.finrank ℝ (LinearMap.ker (internalRangeFisher p w).mulVecLin) = 6 := by
  rw [ker_internalRangeFisher_eq_span_rigidGen p hp hdist hw]
  have hnoncol : 1 < Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction := by
    rw [hp, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
    omega
  have hli : LinearIndependent ℝ (posFlatEquiv K ∘ rigidGen p) :=
    (linearIndependent_rigidGen p hnoncol).map' (posFlatEquiv K).toLinearMap
      (LinearEquiv.ker _)
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- **Global rigid-body group completeness**: on an affinely spanning cluster `p`, any cluster `q`
preserving all pairwise lunar-local ranges comes from a unique Euclidean affine isometry
`Φ : ℝ³ ≃ᵃⁱ[ℝ] ℝ³`. -/
theorem rigidityGroup_complete_of_affineSpan_eq_top (p q : ClusterPos K)
    (hp : affineSpan ℝ (Set.range p) = ⊤)
    (hdists : ∀ a b : ClusterIdx K, ‖q a - q b‖ = ‖p a - p b‖) :
    ∃! Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ a : ClusterIdx K, Φ (p a) = q a := by
  refine existsUnique_affineIsometryEquiv_of_affineSpan_eq_top hp ?_
  rw [areFrameworkCongruent_iff_dist_eq]
  intro a b
  rw [dist_eq_norm, dist_eq_norm, hdists a b]

/-- **Continuous rigid-motion paths lie in `SO(3)`**: any continuous family of
pairwise-range-preserving deformations `t ↦ q t` starting at `q t₀ = p` on a connected parameter
space `T` induces proper rotations `Q t ∈ specialOrthogonalGroup (Fin 3) ℝ` (`det (Q t) = 1`). -/
theorem continuous_rigidityPath_mem_SO3 {T : Type*} [TopologicalSpace T] [ConnectedSpace T]
    (p : ClusterPos K) (hp : affineSpan ℝ (Set.range p) = ⊤)
    (q : T → ClusterPos K) (hq_cont : Continuous q) (t₀ : T) (hq₀ : q t₀ = p)
    (hdists : ∀ t : T, ∀ a b : ClusterIdx K, ‖q t a - q t b‖ = ‖p a - p b‖) :
    ∀ t : T, ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3)),
      Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      ∀ a : ClusterIdx K, q t a = vec3ToEucl (Q *ᵥ (p a).ofLp) + b := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℝ (Set.range fun j : ClusterIdx K ↦ p j - p stationIdx)
  have hS : S = ⊤ := by
    have hdir := congrArg AffineSubspace.direction hp
    rwa [direction_affineSpan, AffineSubspace.direction_top,
      vectorSpan_range_eq_span_range_vsub_right ℝ p stationIdx] at hdir
  have hfin_le : 3 ≤ Module.finrank ℝ S := by
    rw [hS, finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨bCoords, hb_li, hb_mem⟩ :=
    Submodule.le_finrank_span_iff_exists_linearIndependent.mp hfin_le
  let idx : Fin 3 → ClusterIdx K := fun k ↦ (hb_mem k).choose
  have hidx_eq : ∀ k : Fin 3, p (idx k) - p stationIdx = bCoords k := fun k ↦
    (hb_mem k).choose_spec
  let Bmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r k ↦ (bCoords k) r
  have hBmat_unit : IsUnit Bmat.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    have hli' : LinearIndependent ℝ (fun k : Fin 3 ↦ (bCoords k).ofLp) :=
      hb_li.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap (LinearEquiv.ker _)
    have hinj : Function.Injective Bmat.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hsum : ∑ k : Fin 3, x k • (bCoords k).ofLp = 0 := by
        ext r
        have hxr := congrFun hx r
        simpa [Bmat, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply, Pi.smul_apply] using
          hxr
      exact funext (Fintype.linearIndependent_iff.mp hli' x hsum)
    have hbij : Function.Bijective Bmat.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let fEquiv := LinearEquiv.ofBijective Bmat.mulVecLin hbij
    let Binv : Matrix (Fin 3) (Fin 3) ℝ :=
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) fEquiv.symm.toLinearMap
    have hmul_one : Bmat * Binv = 1 := by
      ext r c
      have hcol : (Bmat *ᵥ Binvᵀ c) r = (1 : Matrix (Fin 3) (Fin 3) ℝ) r c := by
        have hrepr : Bmat *ᵥ (fEquiv.symm (Pi.single c 1)) = Pi.single c (1 : ℝ) :=
          fEquiv.apply_symm_apply (Pi.single c 1)
        have hbinv : Binvᵀ c = fEquiv.symm (Pi.single c 1) := by
          ext j
          simp [Binv]
        rw [hbinv]
        simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using congrFun hrepr r
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using hcol
    have hmul_one' : Binv * Bmat = 1 := by
      ext r c
      have hcol : Binv *ᵥ (Bmatᵀ c) = Pi.single c (1 : ℝ) := by
        have hbm : Bmatᵀ c = fEquiv (Pi.single c 1) := by
          ext j
          simp [fEquiv, Matrix.mulVec, dotProduct, Pi.single_apply]
        have hbi : Binv *ᵥ (fEquiv (Pi.single c 1)) = fEquiv.symm (fEquiv (Pi.single c 1)) := by
          have hrep := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (Fin 3))
            (Pi.basisFun ℝ (Fin 3)) fEquiv.symm.toLinearMap (fEquiv (Pi.single c 1))
          have hbe (y : Fin 3 → ℝ) : ⇑((Pi.basisFun ℝ (Fin 3)).repr y) = y := by
            ext j; simp
          rw [hbe, hbe] at hrep
          exact hrep
        rw [hbm, hbi, fEquiv.symm_apply_apply]
      have hc := congrFun hcol r
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using
        hc
    exact ⟨⟨Bmat, Binv, hmul_one, hmul_one'⟩, rfl⟩
  let stdB := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let Φ : T → EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) := fun t ↦
    (rigidityGroup_complete_of_affineSpan_eq_top p (q t) hp (hdists t)).choose
  have hΦ_spec : ∀ t a, Φ t (p a) = q t a := fun t ↦
    (rigidityGroup_complete_of_affineSpan_eq_top p (q t) hp (hdists t)).choose_spec.1
  let Qmat : T → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
    LinearMap.toMatrix stdB stdB (Φ t).linearIsometryEquiv.toLinearMap
  have hQ_orth : ∀ t, Qmat t ∈ Matrix.orthogonalGroup (Fin 3) ℝ := fun t ↦ by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Qmat]
    have hcol : ∀ k r, LinearMap.toMatrix stdB stdB (Φ t).linearIsometryEquiv.toLinearMap r k =
        ⟪stdB r, (Φ t).linearIsometryEquiv (stdB k)⟫_ℝ := fun k r ↦ by
      simp [LinearMap.toMatrix_apply, stdB, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp_rw [hcol]
    have horth := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
    have hiso : ⟪(Φ t).linearIsometryEquiv (stdB i),
        (Φ t).linearIsometryEquiv (stdB j)⟫_ℝ = ⟪stdB i, stdB j⟫_ℝ :=
      (Φ t).linearIsometryEquiv.inner_map_map _ _
    have hsum : ∑ x : Fin 3, ⟪stdB x, (Φ t).linearIsometryEquiv (stdB i)⟫_ℝ *
        ⟪stdB x, (Φ t).linearIsometryEquiv (stdB j)⟫_ℝ =
        ⟪(Φ t).linearIsometryEquiv (stdB i), (Φ t).linearIsometryEquiv (stdB j)⟫_ℝ := by
      have hb := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner
        ((Φ t).linearIsometryEquiv (stdB i)) ((Φ t).linearIsometryEquiv (stdB j))
      change ∑ x : Fin 3,
          ⟪(Φ t).linearIsometryEquiv (stdB i), stdB x⟫_ℝ *
            ⟪stdB x, (Φ t).linearIsometryEquiv (stdB j)⟫_ℝ =
          ⟪(Φ t).linearIsometryEquiv (stdB i), (Φ t).linearIsometryEquiv (stdB j)⟫_ℝ at hb
      simpa only [real_inner_comm ((Φ t).linearIsometryEquiv (stdB i))] using hb
    rw [hsum, hiso]
    exact (orthonormal_iff_ite.mp horth) i j
  have hQ_mul : ∀ t, Qmat t * Bmat =
      Matrix.of fun r (k : Fin 3) ↦ (q t (idx k) - q t stationIdx) r := fun t ↦ by
    ext r k
    rw [Matrix.mul_apply, Matrix.of_apply]
    have hcol : (Qmat t *ᵥ (bCoords k).ofLp) r =
        ((Φ t).linearIsometryEquiv (bCoords k)) r := by
      have hrep := LinearMap.toMatrix_mulVec_repr stdB stdB
        (Φ t).linearIsometryEquiv.toLinearMap (bCoords k)
      have hbe (x : EuclideanSpace ℝ (Fin 3)) : ⇑(stdB.repr x) = x.ofLp := by
        ext c; simp [stdB, EuclideanSpace.basisFun_repr]
      rw [hbe, hbe] at hrep
      exact congr_fun hrep r
    have hvsub : (Φ t).linearIsometryEquiv (bCoords k) = q t (idx k) - q t stationIdx := by
      rw [← hidx_eq k, ← hΦ_spec t (idx k), ← hΦ_spec t stationIdx]
      simpa only [vsub_eq_sub] using (Φ t).map_vsub (p (idx k)) (p stationIdx)
    simpa [Bmat, Matrix.mulVec, dotProduct, hvsub] using hcol
  have hQ_eq : ∀ t, Qmat t =
      (Matrix.of fun r (k : Fin 3) ↦ (q t (idx k) - q t stationIdx) r) * Bmat⁻¹ := fun t ↦ by
    rw [← hQ_mul t, Matrix.mul_assoc, Matrix.mul_nonsing_inv Bmat hBmat_unit, Matrix.mul_one]
  have hQ_cont : Continuous Qmat := by
    have hcont_m : Continuous fun t ↦
        Matrix.of fun r (k : Fin 3) ↦ (q t (idx k) - q t stationIdx) r :=
      continuous_matrix fun r k ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) r).comp
          (((continuous_apply (idx k)).comp hq_cont).sub
            ((continuous_apply stationIdx).comp hq_cont)))
    simp_rw [funext hQ_eq]
    exact hcont_m.mul continuous_const
  have hdet_cont : Continuous fun t ↦ (Qmat t).det := hQ_cont.matrix_det
  have hdet_pm : ∀ t, (Qmat t).det = 1 ∨ (Qmat t).det = -1 := fun t ↦ by
    have hmem := hQ_orth t
    rw [Matrix.mem_orthogonalGroup_iff'] at hmem
    have hsq : (Qmat t).det ^ 2 = 1 := by
      calc (Qmat t).det ^ 2 = (Qmat t)ᵀ.det * (Qmat t).det := by rw [det_transpose, sq]
        _ = ((Qmat t)ᵀ * Qmat t).det := (det_mul _ _).symm
        _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by rw [hmem]
        _ = 1 := det_one
    exact sq_eq_one_iff.mp hsq
  have hQ_t₀ : Qmat t₀ = 1 := by
    have hΦ₀ : Φ t₀ = AffineIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) :=
      ((rigidityGroup_complete_of_affineSpan_eq_top p (q t₀) hp (hdists t₀)).choose_spec.2
        (AffineIsometryEquiv.refl ℝ _) (fun a ↦ by simp [hq₀])).symm
    have hlin0 : (Φ t₀).linearIsometryEquiv.toLinearMap = LinearMap.id := by
      ext x
      rw [hΦ₀]
      rfl
    dsimp only [Qmat]
    rw [hlin0, LinearMap.toMatrix_id]
  have hdet_t₀ : (Qmat t₀).det = 1 := by rw [hQ_t₀, det_one]
  have hdet_one : ∀ t : T, (Qmat t).det = 1 := by
    let S_one : Set T := {t | (Qmat t).det = 1}
    have hclosed₁ : IsClosed S_one := isClosed_eq hdet_cont continuous_const
    have hclosed₂ : IsClosed {t | (Qmat t).det = -1} := isClosed_eq hdet_cont continuous_const
    have hcompl : S_oneᶜ = {t | (Qmat t).det = -1} := by
      ext t; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S_one]
      rcases hdet_pm t with h | h <;> simp [h] <;> norm_num
    have hopen₁ : IsOpen S_one := by
      rw [← isClosed_compl_iff, hcompl]; exact hclosed₂
    have hclopen : IsClopen S_one := ⟨hclosed₁, hopen₁⟩
    have hne : S_one.Nonempty := ⟨t₀, hdet_t₀⟩
    have huniv : S_one = Set.univ := hclopen.eq_univ hne
    intro t
    have ht : t ∈ S_one := huniv ▸ Set.mem_univ t
    exact ht
  intro t
  refine ⟨Qmat t, Φ t 0, ⟨hQ_orth t, hdet_one t⟩, fun a ↦ ?_⟩
  rw [← hΦ_spec t a]
  have hlin : (Φ t).linearIsometryEquiv (p a) = vec3ToEucl (Qmat t *ᵥ (p a).ofLp) := by
    ext r
    have hrep := LinearMap.toMatrix_mulVec_repr stdB stdB
      (Φ t).linearIsometryEquiv.toLinearMap (p a)
    have hbe (x : EuclideanSpace ℝ (Fin 3)) : ⇑(stdB.repr x) = x.ofLp := by
      ext c; simp [stdB, EuclideanSpace.basisFun_repr]
    rw [hbe, hbe] at hrep
    exact (congr_fun hrep r).symm
  calc Φ t (p a) = (Φ t).linearIsometryEquiv (p a) + Φ t 0 := by
        simpa [vadd_eq_add] using (Φ t).map_vadd 0 (p a)
    _ = vec3ToEucl (Qmat t *ᵥ (p a).ofLp) + Φ t 0 := by rw [hlin]

end TheoremRigid

/-! ### 3. Clock-Offset Null Space, Clock-Sync Closure, and Sparse Coupling -/

section ClockSync

variable {K : ℕ}

/-- Common clock-offset vector `(0_pos, 1_clk)` in `StateCoord K`. -/
def commonClockShift (K : ℕ) : StateCoord K → ℝ :=
  Sum.elim (0 : PosCoord K → ℝ) (fun _ ↦ 1)

/-- Definitional unfolding of `commonClockShift`. -/
theorem commonClockShift_def (K : ℕ) :
    commonClockShift K = Sum.elim (0 : PosCoord K → ℝ) (fun _ ↦ 1) := rfl

@[simp, grind =]
theorem commonClockShift_inl (K : ℕ) (qa : PosCoord K) :
    commonClockShift K (Sum.inl qa) = 0 := rfl

@[simp, grind =]
theorem commonClockShift_inr (K : ℕ) (q : ClusterIdx K) :
    commonClockShift K (Sum.inr q) = 1 := rfl

/-- Any row vector measuring a clock difference `τ_a - τ_b` alongside arbitrary positional partials
annihilates `commonClockShift K`. -/
theorem pseudorange_row_dot_commonClockShift (r_pos : PosCoord K → ℝ) (a b : ClusterIdx K) :
    Sum.elim r_pos (fun q ↦ (if q = a then (1 : ℝ) else 0) - (if q = b then 1 else 0)) ⬝ᵥ
      commonClockShift K = 0 := by
  classical
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    commonClockShift_inl, commonClockShift_inr, mul_zero, mul_one, Finset.sum_const_zero,
    zero_add, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]

/-- **Clock-sync closure**: when the joint Jacobian `H` splits into a purely positional Jacobian
`H_pos`, clock-difference observables along a connected graph `G` on `ClusterIdx K`, and the
station clock-sync pseudo-observable `e_{stationIdx}`, every null vector of `M = Hᵀ W H` carries
zero energy in all clock coordinates (`v_clk = 0`) and lies purely in `ker H_pos`. -/
theorem ker_syncedJoint_purely_positional {ιP : Type*} [Fintype ιP]
    (H_pos : Matrix ιP (PosCoord K) ℝ) (w_pos : ιP → ℝ) (hw_pos : ∀ i, 0 < w_pos i)
    (G : SimpleGraph (ClusterIdx K)) (hG : G.Connected)
    (w_clk : {e : ClusterIdx K × ClusterIdx K // G.Adj e.1 e.2} → ℝ)
    (hw_clk : ∀ e, 0 < w_clk e) (w_sync : ℝ) (hw_sync : 0 < w_sync) :
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    let H_full : Matrix (ιP ⊕ {e : ClusterIdx K × ClusterIdx K // G.Adj e.1 e.2} ⊕ Unit)
        (StateCoord K) ℝ :=
      Matrix.fromRows
        (Matrix.fromCols H_pos (0 : Matrix ιP (ClusterIdx K) ℝ))
        (Matrix.fromRows
          (Matrix.fromCols (0 : Matrix _ (PosCoord K) ℝ)
            (fun e q ↦ (if q = e.1.1 then (1 : ℝ) else 0) - (if q = e.1.2 then 1 else 0)))
          (Matrix.fromCols (0 : Matrix Unit (PosCoord K) ℝ)
            (fun _ q ↦ if q = stationIdx then (1 : ℝ) else 0)))
    let w_full := Sum.elim w_pos (Sum.elim w_clk (fun _ ↦ w_sync))
    ∀ v : StateCoord K → ℝ,
      fisherMatrix H_full w_full *ᵥ v = 0 →
        (∀ q : ClusterIdx K, v (Sum.inr q) = 0) ∧ H_pos *ᵥ (v ∘ Sum.inl) = 0 := by
  classical
  intro _ H_full w_full v hv
  have hw_all : ∀ i, 0 < w_full i := by
    rintro (i | e | ⟨⟩)
    · exact hw_pos i
    · exact hw_clk e
    · exact hw_sync
  have hHv : H_full *ᵥ v = 0 := (fisherMatrix_mulVec_eq_zero_iff H_full hw_all v).mp hv
  have hpos_v : H_pos *ᵥ (v ∘ Sum.inl) = 0 := by
    ext i
    have hi := congrFun hHv (Sum.inl i)
    rw [Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type (α₁ := PosCoord K) (α₂ := ClusterIdx K)] at hi
    simpa [H_full, Matrix.mulVec, dotProduct] using hi
  have hsync_v : v (Sum.inr stationIdx) = 0 := by
    have hs := congrFun hHv (Sum.inr (Sum.inr ()))
    rw [Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type (α₁ := PosCoord K) (α₂ := ClusterIdx K)] at hs
    have hL : (∑ qa : PosCoord K,
        H_full (Sum.inr (Sum.inr ())) (Sum.inl qa) * v (Sum.inl qa)) = 0 := by
      refine Finset.sum_eq_zero fun qa _ ↦ ?_
      have h0 : H_full (Sum.inr (Sum.inr ())) (Sum.inl qa) = 0 := by
        dsimp only [H_full, Matrix.fromRows, Matrix.fromCols, Matrix.of_apply]
        rfl
      rw [h0, zero_mul]
    have hR : (∑ q : ClusterIdx K,
        H_full (Sum.inr (Sum.inr ())) (Sum.inr q) * v (Sum.inr q)) =
        v (Sum.inr stationIdx) := by
      have hterm : ∀ q : ClusterIdx K,
          H_full (Sum.inr (Sum.inr ())) (Sum.inr q) * v (Sum.inr q) =
            if q = stationIdx then v (Sum.inr q) else 0 := fun q ↦ by
        have hv0 : H_full (Sum.inr (Sum.inr ())) (Sum.inr q) =
            if q = stationIdx then (1 : ℝ) else 0 := by
          dsimp only [H_full, Matrix.fromRows, Matrix.fromCols, Matrix.of_apply]
          rfl
        rw [hv0]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hL, hR, zero_add] at hs
    exact hs
  have hedge_v : ∀ a b : ClusterIdx K, G.Adj a b → v (Sum.inr a) = v (Sum.inr b) := by
    intro a b hab
    have he := congrFun hHv (Sum.inr (Sum.inl ⟨(a, b), hab⟩))
    rw [Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type (α₁ := PosCoord K) (α₂ := ClusterIdx K)] at he
    have hL : (∑ qa : PosCoord K,
        H_full (Sum.inr (Sum.inl ⟨(a, b), hab⟩)) (Sum.inl qa) * v (Sum.inl qa)) = 0 := by
      refine Finset.sum_eq_zero fun qa _ ↦ ?_
      have h0 : H_full (Sum.inr (Sum.inl ⟨(a, b), hab⟩)) (Sum.inl qa) = 0 := by
        dsimp only [H_full, Matrix.fromRows, Matrix.fromCols, Matrix.of_apply]
        rfl
      rw [h0, zero_mul]
    have hR : (∑ q : ClusterIdx K,
        H_full (Sum.inr (Sum.inl ⟨(a, b), hab⟩)) (Sum.inr q) * v (Sum.inr q)) =
        v (Sum.inr a) - v (Sum.inr b) := by
      have hterm : ∀ q : ClusterIdx K,
          H_full (Sum.inr (Sum.inl ⟨(a, b), hab⟩)) (Sum.inr q) * v (Sum.inr q) =
            (if q = a then v (Sum.inr q) else 0) - (if q = b then v (Sum.inr q) else 0) :=
        fun q ↦ by
          have hv0 : H_full (Sum.inr (Sum.inl ⟨(a, b), hab⟩)) (Sum.inr q) =
              (if q = a then (1 : ℝ) else 0) - (if q = b then 1 else 0) := by
            dsimp only [H_full, Matrix.fromRows, Matrix.fromCols, Matrix.of_apply]
            rfl
          rw [hv0]
          split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hL, hR, zero_add] at he
    exact sub_eq_zero.mp he
  have hclk_zero : ∀ q : ClusterIdx K, v (Sum.inr q) = 0 := by
    intro q
    obtain ⟨w⟩ := hG q stationIdx
    suffices h : ∀ {x y : ClusterIdx K}, G.Walk x y → v (Sum.inr x) = v (Sum.inr y) by
      rw [h w, hsync_v]
    intro x y walk
    induction walk with
    | nil => rfl
    | cons hadj _ ih => exact (hedge_v _ _ hadj).trans ih
  exact ⟨hclk_zero, hpos_v⟩

/-- **Sparse three-satellite one-way pseudorange nullity**: with `K = 3` satellites, 3
station-to-satellite one-way pseudoranges `⟨u_k, δr_S⟩ - δτ_k` (after station clock-sync
`δτ_S = 0` and fixed `δr_k = 0`) and 3 inter-satellite pseudoranges constraining only clock
differences `δτ_i - δτ_j` (`δτ₁ = δτ₂ = δτ₃ = α`), the system on `(δr_S, α) ∈ ℝ³ × ℝ` always
has a nontrivial null vector `(drS, α) ≠ (0, 0)`. -/
theorem sparse_three_sat_pseudorange_nullity (u : Fin 3 → (Fin 3 → ℝ)) :
    ∃ (drS : Fin 3 → ℝ) (α : ℝ), (drS ≠ 0 ∨ α ≠ 0) ∧
      (∀ k : Fin 3, u k ⬝ᵥ drS - α = 0) := by
  let L : (Fin 3 → ℝ) × ℝ →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun p k ↦ u k ⬝ᵥ p.1 - p.2
      map_add' := fun p q ↦ by
        ext k; simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, Pi.add_apply]; ring
      map_smul' := fun c p ↦ by
        ext k
        simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul,
          Pi.smul_apply, RingHom.id_apply]
        ring }
  have hfin : Module.finrank ℝ (LinearMap.range L) < Module.finrank ℝ ((Fin 3 → ℝ) × ℝ) := by
    have hle : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin 3 → ℝ) :=
      Submodule.finrank_le (LinearMap.range L)
    have hdim1 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
    have hdim2 : Module.finrank ℝ ((Fin 3 → ℝ) × ℝ) = 4 := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    omega
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := L.finrank_range_add_finrank_ker
    omega
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨⟨drS, α⟩, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  refine ⟨drS, α, ?_, fun k ↦ congrFun (LinearMap.mem_ker.mp hmem) k⟩
  by_contra hboth
  push Not at hboth
  exact hne (Prod.ext hboth.1 hboth.2)

/-- **Selective clock-position coupling**: when the 3 station-to-satellite look directions `u`
are linearly independent, any nontrivial one-way pseudorange null vector `(drS, α)` couples
nonzero station displacement `drS ≠ 0` with nonzero common satellite clock bias `α ≠ 0`.
Conversely, once `drS = 0` is pinned, the satellite clock bias `α` vanishes as well. -/
theorem sparse_three_sat_pseudorange_coupling
    (u : Fin 3 → (Fin 3 → ℝ)) (hu : LinearIndependent ℝ u) :
    (∃ (drS : Fin 3 → ℝ) (α : ℝ), drS ≠ 0 ∧ α ≠ 0 ∧
      (∀ k : Fin 3, u k ⬝ᵥ drS - α = 0)) ∧
    (∀ α : ℝ, (∀ k : Fin 3, u k ⬝ᵥ (0 : Fin 3 → ℝ) - α = 0) → α = 0) := by
  refine ⟨?_, fun α h ↦ ?_⟩
  · obtain ⟨drS, α, hne, hker⟩ := sparse_three_sat_pseudorange_nullity u
    have hα : α ≠ 0 := by
      intro h0
      have hdrS_orth : ∀ k : Fin 3, u k ⬝ᵥ drS = 0 := fun k ↦ by
        simpa [h0] using hker k
      have hspan : Submodule.span ℝ (Set.range u) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hu, Fintype.card_fin, Module.finrank_fin_fun]
      have hdrS_mem : drS ∈ Submodule.span ℝ (Set.range u) := by
        rw [hspan]; exact Submodule.mem_top
      have hdot_all : ∀ y ∈ Submodule.span ℝ (Set.range u), y ⬝ᵥ drS = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx =>
            rcases hx with ⟨k, rfl⟩
            exact hdrS_orth k
        | zero => exact zero_dotProduct drS
        | add _ _ _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
        | smul c _ _ ha => rw [smul_dotProduct, ha, smul_zero]
      have hself : drS ⬝ᵥ drS = 0 := hdot_all drS hdrS_mem
      have hdrS0 : drS = 0 := by
        ext i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (drS j)).mp
          hself i (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hi
      exact hne.elim (fun h ↦ h hdrS0) (fun hne0 ↦ hne0 h0)
    have hdrS : drS ≠ 0 := by
      intro h0
      have h0' := hker 0
      rw [h0, dotProduct_zero, zero_sub, neg_eq_zero] at h0'
      exact hα h0'
    exact ⟨drS, α, hdrS, hα, hker⟩
  · have h0 := h 0
    simpa only [dotProduct_zero, zero_sub, neg_eq_zero] using h0

end ClockSync

end Papers.arxiv_2607_02566
