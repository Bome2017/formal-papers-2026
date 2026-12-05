module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, Cole Kelson-Packer, "A
   majorization relation for a sum of two tensor products of positive semidefinite operators",
   arXiv:2607.07913, https://arxiv.org/abs/2607.07913. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.UpperLower.Basic
public import Papers.arxiv_2607_07913.TensorHilbert
import Mathlib.Data.Finset.Sort

/-!
# Linear Programming Reduction from Theorem 1.1 to Theorem 1.2

This module formalizes Section 2 (`\label{sec: reduction}`) of `arXiv:2607.07913`, establishing
the reduction of the separable Ky Fan majorization relation (Theorem 1.1) to the majorization
relation for sums of downward-closed product-basis projectors (Theorem 1.2). All results,
including the cited linear programming bounds of Alhejji (2025, Theorem 3.2 and Section 3.3),
are proved directly under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.07913».lpObjective`, `Papers.«arxiv-2607.07913».prefixBasisProj`,
  `Papers.«arxiv-2607.07913».IsLPFeasible`, `Papers.«arxiv-2607.07913».lpOptVal`:
  the alignment linear program and its optimal value $\upsilon_k(X, Y)$.
* `Papers.«arxiv-2607.07913».topEigSum_add_le_lpOptVal`:
  the LP upper bound $\sigma_k(X + Y) \le \upsilon_k(X, Y)$ (Alhejji 2025, Theorem 3.2).
* `Papers.«arxiv-2607.07913».lpOptVal_eq_topEigSum_add_of_common_basis`:
  exactness $\upsilon_k(X, Y) = \sigma_k(X + Y)$ for simultaneously diagonalizable operators
  (Alhejji 2025, Section 3.3).
* `Papers.«arxiv-2607.07913».downwardEigenOrder`, `Papers.«arxiv-2607.07913».topDownwardSet`,
  `Papers.«arxiv-2607.07913».eigenvalues_piTensorProductMap_eq_sorted`:
  downward-closed linear extension of the product order for tensor-product eigenvalues.
* `Papers.«arxiv-2607.07913».majorizedBy_tensor_add_sortedOp`,
  `Papers.«arxiv-2607.07913».majorizedBy_tensor_add_tensorEigVec`,
  `Papers.«arxiv-2607.07913».reduction_main_of_proj_majorization`:
  Section 2 reduction from Theorem 1.2 to Theorem 1.1.

## Source correspondence

* Section `\label{sec: reduction}` (`main.tex`, lines 116–190):
  alignment linear program (eqs. (2.3)–(2.6)), LP upper bound and simultaneous-diagonalization
  equality, downward-closed eigenbasis prefixes $\Omega_\ell^{(A)}, \Omega_\ell^{(B)}$, and the
  reduction from Theorem 1.2 to Theorem 1.1 (eqs. (1.1) and (2.1)).
-/

public section

namespace Papers.arxiv_2607_07913

open scoped TensorHilbert PiTensorProduct InnerProductSpace BigOperators TensorProduct

/-! ### 1. The Alignment Linear Program -/

section AlignmentLP

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Objective function $\sum_i w_i^{(X)} \lambda_i(X) + \sum_i w_i^{(Y)} \lambda_i(Y)$ of the
alignment linear program. -/
noncomputable def lpObjective {X Y : E →ₗ[𝕜] E} (hX : X.IsSymmetric) (hY : Y.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N) (wX wY : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, wX i * hX.eigenvalues hN i + ∑ i : Fin N, wY i * hY.eigenvalues hN i

theorem lpObjective_def {X Y : E →ₗ[𝕜] E} (hX : X.IsSymmetric) (hY : Y.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N) (wX wY : Fin N → ℝ) :
    lpObjective hX hY hN wX wY =
      ∑ i : Fin N, wX i * hX.eigenvalues hN i + ∑ i : Fin N, wY i * hY.eigenvalues hN i := by
  rfl

/-- Orthogonal projector $\sum_{i < \ell} \ket{b_i}\bra{b_i}$ onto the first $\ell$ vectors of an
orthonormal basis `b : OrthonormalBasis (Fin N) 𝕜 E`. -/
noncomputable def prefixBasisProj {N : ℕ}
    (b : OrthonormalBasis (Fin N) 𝕜 E) (ℓ : ℕ) : E →ₗ[𝕜] E :=
  basisSubsetProj b (Finset.univ.filter fun i : Fin N ↦ i.val < ℓ)

omit [FiniteDimensional 𝕜 E] in
theorem prefixBasisProj_def {N : ℕ} (b : OrthonormalBasis (Fin N) 𝕜 E) (ℓ : ℕ) :
    prefixBasisProj b ℓ =
      basisSubsetProj b (Finset.univ.filter fun i : Fin N ↦ i.val < ℓ) := by
  rfl

omit [FiniteDimensional 𝕜 E] in
/-- `prefixBasisProj b ℓ` is symmetric. -/
theorem isSymmetric_prefixBasisProj {N : ℕ} (b : OrthonormalBasis (Fin N) 𝕜 E) (ℓ : ℕ) :
    (prefixBasisProj b ℓ).IsSymmetric :=
  isSymmetric_basisSubsetProj b _

/-- Feasibility predicate for the alignment linear program at parameter `k` with respect to
orthonormal eigenbases `bX` and `bY`. -/
def IsLPFeasible {N : ℕ} (hN : Module.finrank 𝕜 E = N)
    (bX bY : OrthonormalBasis (Fin N) 𝕜 E) (k : ℕ) (wX wY : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, 0 ≤ wX i ∧ wX i ≤ 1 ∧ 0 ≤ wY i ∧ wY i ≤ 1) ∧
  (∑ i : Fin N, wX i = k ∧ ∑ i : Fin N, wY i = k) ∧
  (∀ ℓx ℓy : ℕ, 1 ≤ ℓx → ℓx ≤ N → 1 ≤ ℓy → ℓy ≤ N →
    (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < ℓx), wX i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < ℓy), wY i) ≤
      topEigSum
        ((isSymmetric_basisSubsetProj bX (Finset.univ.filter fun i : Fin N ↦ i.val < ℓx)).add
          (isSymmetric_basisSubsetProj bY (Finset.univ.filter fun i : Fin N ↦ i.val < ℓy)))
        hN k)

theorem isLPFeasible_iff {N : ℕ} (hN : Module.finrank 𝕜 E = N)
    (bX bY : OrthonormalBasis (Fin N) 𝕜 E) (k : ℕ) (wX wY : Fin N → ℝ) :
    IsLPFeasible hN bX bY k wX wY ↔
      (∀ i : Fin N, 0 ≤ wX i ∧ wX i ≤ 1 ∧ 0 ≤ wY i ∧ wY i ≤ 1) ∧
      (∑ i : Fin N, wX i = k ∧ ∑ i : Fin N, wY i = k) ∧
      (∀ ℓx ℓy : ℕ, 1 ≤ ℓx → ℓx ≤ N → 1 ≤ ℓy → ℓy ≤ N →
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < ℓx), wX i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < ℓy), wY i) ≤
          topEigSum
            ((isSymmetric_basisSubsetProj bX (Finset.univ.filter fun i : Fin N ↦ i.val < ℓx)).add
              (isSymmetric_basisSubsetProj bY (Finset.univ.filter fun i : Fin N ↦ i.val < ℓy)))
            hN k) := by
  rfl

/-- Optimal value $\upsilon_k(X, Y)$ of the alignment linear program. -/
noncomputable def lpOptVal {X Y : E →ₗ[𝕜] E} (hX : X.IsSymmetric) (hY : Y.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N)
    (bX bY : OrthonormalBasis (Fin N) 𝕜 E) (k : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ wX wY, IsLPFeasible hN bX bY k wX wY ∧ v = lpObjective hX hY hN wX wY}

theorem lpOptVal_def {X Y : E →ₗ[𝕜] E} (hX : X.IsSymmetric) (hY : Y.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N)
    (bX bY : OrthonormalBasis (Fin N) 𝕜 E) (k : ℕ) :
    lpOptVal hX hY hN bX bY k =
      sSup {v : ℝ | ∃ wX wY, IsLPFeasible hN bX bY k wX wY ∧ v = lpObjective hX hY hN wX wY} := by
  rfl

/-- The feasible objective values of the alignment linear program are bounded above. -/
theorem bddAbove_lpObjective {X Y : E →ₗ[𝕜] E} (hX : X.IsSymmetric) (hY : Y.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N)
    (bX bY : OrthonormalBasis (Fin N) 𝕜 E) (k : ℕ) :
    BddAbove {v : ℝ | ∃ wX wY, IsLPFeasible hN bX bY k wX wY ∧
      v = lpObjective hX hY hN wX wY} := by
  refine ⟨∑ i : Fin N, |hX.eigenvalues hN i| + ∑ i : Fin N, |hY.eigenvalues hN i|, ?_⟩
  rintro v ⟨wX, wY, ⟨hbnd, _, _⟩, rfl⟩
  rw [lpObjective_def]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
  · obtain ⟨h0, h1, _, _⟩ := hbnd i
    calc
      wX i * hX.eigenvalues hN i ≤ |wX i * hX.eigenvalues hN i| := le_abs_self _
      _ = |wX i| * |hX.eigenvalues hN i| := abs_mul _ _
      _ = wX i * |hX.eigenvalues hN i| := by rw [abs_of_nonneg h0]
      _ ≤ 1 * |hX.eigenvalues hN i| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |hX.eigenvalues hN i| := one_mul _
  · obtain ⟨_, _, h0, h1⟩ := hbnd i
    calc
      wY i * hY.eigenvalues hN i ≤ |wY i * hY.eigenvalues hN i| := le_abs_self _
      _ = |wY i| * |hY.eigenvalues hN i| := abs_mul _ _
      _ = wY i * |hY.eigenvalues hN i| := by rw [abs_of_nonneg h0]
      _ ≤ 1 * |hY.eigenvalues hN i| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |hY.eigenvalues hN i| := one_mul _

/-! ### 2. LP Upper Bound (Alhejji 2025, Theorem 3.2) -/

omit [FiniteDimensional 𝕜 E] in
private lemma re_inner_diagOp_self {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (c : ι → ℝ) (v : E) :
    RCLike.re ⟪diagOp b c v, v⟫_𝕜 = ∑ i : ι, ‖⟪b i, v⟫_𝕜‖ ^ 2 * c i := by
  have hv : diagOp b c v = ∑ i : ι, (⟪b i, v⟫_𝕜 * (c i : 𝕜)) • b i := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, diagOp_apply_basis, smul_smul, b.repr_apply_apply]
  rw [hv, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, (starRingEnd 𝕜).map_mul, RCLike.conj_ofReal]
  calc
    RCLike.re ((starRingEnd 𝕜 ⟪b i, v⟫_𝕜 * (c i : 𝕜)) * ⟪b i, v⟫_𝕜)
        = RCLike.re ((c i : 𝕜) * (starRingEnd 𝕜 ⟪b i, v⟫_𝕜 * ⟪b i, v⟫_𝕜)) := by
          ring_nf
    _ = RCLike.re ((c i : 𝕜) * ((‖⟪b i, v⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) := by
          rw [RCLike.conj_mul, RCLike.ofReal_pow]
    _ = ‖⟪b i, v⟫_𝕜‖ ^ 2 * c i := by
          rw [← RCLike.ofReal_mul, RCLike.ofReal_re, mul_comm]

omit [FiniteDimensional 𝕜 E] in
private lemma re_inner_basisSubsetProj_self {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (S : Finset ι) (v : E) :
    RCLike.re ⟪basisSubsetProj b S v, v⟫_𝕜 = ∑ i ∈ S, ‖⟪b i, v⟫_𝕜‖ ^ 2 := by
  classical
  rw [basisSubsetProj_eq_diagOp, re_inner_diagOp_self, ← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  · exact fun i _ hi ↦ by simp [hi]

omit [FiniteDimensional 𝕜 E] in
private lemma eq_diagOp_of_eigenbasis {ι : Type*} [Fintype ι]
    {T : E →ₗ[𝕜] E} (b : OrthonormalBasis ι 𝕜 E) (c : ι → ℝ)
    (hdiag : ∀ i, T (b i) = (c i : 𝕜) • b i) :
    T = diagOp b c := by
  apply b.toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis, hdiag i, diagOp_apply_basis]

omit [FiniteDimensional 𝕜 E] in
private lemma sum_sq_norm_inner_le_one {N k : ℕ} (hk : k ≤ N)
    (B : OrthonormalBasis (Fin N) 𝕜 E) (v : E) (hv : ‖v‖ = 1) :
    ∑ r : Fin k, ‖⟪v, B ⟨r.val, lt_of_lt_of_le r.isLt hk⟩⟫_𝕜‖ ^ 2 ≤ 1 := by
  have hswap : ∀ r : Fin k,
      ‖⟪v, B ⟨r.val, lt_of_lt_of_le r.isLt hk⟩⟫_𝕜‖ ^ 2 =
        ‖⟪B ⟨r.val, lt_of_lt_of_le r.isLt hk⟩, v⟫_𝕜‖ ^ 2 := fun r ↦ by
    rw [← norm_inner_symm]
  simp_rw [hswap]
  have hbij :
      ∑ r : Fin k, ‖⟪B ⟨r.val, lt_of_lt_of_le r.isLt hk⟩, v⟫_𝕜‖ ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k), ‖⟪B j, v⟫_𝕜‖ ^ 2 := by
    refine Finset.sum_bij (fun (r : Fin k) _ ↦ (⟨r.val, lt_of_lt_of_le r.isLt hk⟩ : Fin N))
      (fun r _ ↦ by simp) (fun r₁ _ r₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
      (fun j hj ↦ ?_) (fun r _ ↦ rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [hbij]
  calc
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k), ‖⟪B j, v⟫_𝕜‖ ^ 2
        ≤ ∑ j : Fin N, ‖⟪B j, v⟫_𝕜‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    _ = ‖v‖ ^ 2 := B.sum_sq_norm_inner_right v
    _ = 1 := by rw [hv, one_pow]

private lemma isLPFeasible_of_orthonormalBasis {N k : ℕ} (hN : Module.finrank 𝕜 E = N) (hk : k ≤ N)
    (bX bY B : OrthonormalBasis (Fin N) 𝕜 E) :
    IsLPFeasible hN bX bY k
      (fun i ↦ ∑ r : Fin k, ‖⟪bX i, B ⟨r.val, lt_of_lt_of_le r.isLt hk⟩⟫_𝕜‖ ^ 2)
      (fun i ↦ ∑ r : Fin k, ‖⟪bY i, B ⟨r.val, lt_of_lt_of_le r.isLt hk⟩⟫_𝕜‖ ^ 2) := by
  let u : Fin k → E := fun r ↦ B ⟨r.val, lt_of_lt_of_le r.isLt hk⟩
  have hu : Orthonormal 𝕜 u := by
    refine ⟨fun r ↦ B.orthonormal.1 _, fun r₁ r₂ hr ↦ B.orthonormal.2 ?_⟩
    intro heq
    exact hr (Fin.ext (congrArg (Fin.val : Fin N → ℕ) heq))
  refine ⟨fun i ↦ ?_, ⟨?_, ?_⟩, fun ℓx ℓy _ _ _ _ ↦ ?_⟩
  · exact ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
      sum_sq_norm_inner_le_one hk B (bX i) (bX.orthonormal.1 i),
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
      sum_sq_norm_inner_le_one hk B (bY i) (bY.orthonormal.1 i)⟩
  · rw [Finset.sum_comm]
    have hterm : ∀ r : Fin k, ∑ i : Fin N, ‖⟪bX i, u r⟫_𝕜‖ ^ 2 = 1 := fun r ↦ by
      rw [bX.sum_sq_norm_inner_right (u r), hu.1 r, one_pow]
    simp [u, hterm]
  · rw [Finset.sum_comm]
    have hterm : ∀ r : Fin k, ∑ i : Fin N, ‖⟪bY i, u r⟫_𝕜‖ ^ 2 = 1 := fun r ↦ by
      rw [bY.sum_sq_norm_inner_right (u r), hu.1 r, one_pow]
    simp [u, hterm]
  · let Sx := Finset.univ.filter fun i : Fin N ↦ i.val < ℓx
    let Sy := Finset.univ.filter fun i : Fin N ↦ i.val < ℓy
    have hlhs :
        (∑ i ∈ Sx, ∑ r : Fin k, ‖⟪bX i, u r⟫_𝕜‖ ^ 2) +
          (∑ i ∈ Sy, ∑ r : Fin k, ‖⟪bY i, u r⟫_𝕜‖ ^ 2) =
        ∑ r : Fin k, RCLike.re ⟪(basisSubsetProj bX Sx + basisSubsetProj bY Sy) (u r),
          u r⟫_𝕜 := by
      simp only [LinearMap.add_apply, inner_add_left, map_add, Finset.sum_add_distrib,
        re_inner_basisSubsetProj_self]
      congr 1 <;> rw [Finset.sum_comm]
    change (∑ i ∈ Sx, ∑ r : Fin k, ‖⟪bX i, u r⟫_𝕜‖ ^ 2) +
      (∑ i ∈ Sy, ∑ r : Fin k, ‖⟪bY i, u r⟫_𝕜‖ ^ 2) ≤ _
    rw [hlhs]
    simpa [Fintype.card_fin] using
      sum_re_inner_le_topEigSum
        ((isSymmetric_basisSubsetProj bX Sx).add (isSymmetric_basisSubsetProj bY Sy)) hN hu

/-- Any pair of orthonormal eigenbases yields an alignment LP feasible point achieving
$\sigma_k(X + Y)$, proving $\sigma_k(X + Y) \le \upsilon_k(X, Y)$ (Alhejji 2025, Theorem 3.2). -/
theorem topEigSum_add_le_lpOptVal {X Y : E →ₗ[𝕜] E}
    (hX : X.IsSymmetric) (hY : Y.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N)
    (bX bY : OrthonormalBasis (Fin N) 𝕜 E)
    (hbX : ∀ i : Fin N, X (bX i) = ((hX.eigenvalues hN i : ℝ) : 𝕜) • bX i)
    (hbY : ∀ i : Fin N, Y (bY i) = ((hY.eigenvalues hN i : ℝ) : 𝕜) • bY i)
    {k : ℕ} (hk : k ≤ N) :
    topEigSum (hX.add hY) hN k ≤ lpOptVal hX hY hN bX bY k := by
  let B := (hX.add hY).eigenvectorBasis hN
  let u : Fin k → E := fun r ↦ B ⟨r.val, lt_of_lt_of_le r.isLt hk⟩
  let wX : Fin N → ℝ := fun i ↦ ∑ r : Fin k, ‖⟪bX i, u r⟫_𝕜‖ ^ 2
  let wY : Fin N → ℝ := fun i ↦ ∑ r : Fin k, ‖⟪bY i, u r⟫_𝕜‖ ^ 2
  have hfeas : IsLPFeasible hN bX bY k wX wY := isLPFeasible_of_orthonormalBasis hN hk bX bY B
  have hobj : lpObjective hX hY hN wX wY = topEigSum (hX.add hY) hN k := by
    rw [← sum_re_inner_eigenvectorBasis_eq_topEigSum (hX.add hY) hN hk, lpObjective_def]
    have hXdiag : X = diagOp bX (hX.eigenvalues hN) := eq_diagOp_of_eigenbasis bX _ hbX
    have hYdiag : Y = diagOp bY (hY.eigenvalues hN) := eq_diagOp_of_eigenbasis bY _ hbY
    have hinner : ∀ r : Fin k,
        RCLike.re ⟪(X + Y) (u r), u r⟫_𝕜 =
          (∑ i : Fin N, ‖⟪bX i, u r⟫_𝕜‖ ^ 2 * hX.eigenvalues hN i) +
            (∑ i : Fin N, ‖⟪bY i, u r⟫_𝕜‖ ^ 2 * hY.eigenvalues hN i) := fun r ↦ by
      rw [LinearMap.add_apply, inner_add_left, map_add]
      congr 1
      · conv_lhs => rw [hXdiag]
        exact re_inner_diagOp_self bX (hX.eigenvalues hN) (u r)
      · conv_lhs => rw [hYdiag]
        exact re_inner_diagOp_self bY (hY.eigenvalues hN) (u r)
    change ∑ i : Fin N, wX i * hX.eigenvalues hN i + ∑ i : Fin N, wY i * hY.eigenvalues hN i =
      ∑ r : Fin k, RCLike.re ⟪(X + Y) (u r), u r⟫_𝕜
    simp_rw [hinner, Finset.sum_add_distrib, wX, wY, Finset.sum_mul]
    congr 1 <;> rw [Finset.sum_comm]
  rw [lpOptVal_def]
  exact le_csSup (bddAbove_lpObjective hX hY hN bX bY k) ⟨wX, wY, hfeas, hobj.symm⟩

/-! ### 3. Simultaneous Diagonalization Equality (Alhejji 2025, Section 3.3) -/

private lemma card_filter_lt {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ j.val < k).card = k := by
  have hbij : Finset.univ.filter (fun j : Fin N ↦ j.val < k) =
      (Finset.range k).attach.image
        (fun m ↦ (⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) hk⟩ : Fin N)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨_, hm, h⟩ ↦ h ▸ hm⟩
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact Subtype.ext (congrArg (Fin.val : Fin N → ℕ) h)

private lemma filter_antitone_eq_lt_card {N : ℕ} {f : Fin N → ℝ} (hf : Antitone f) (c : ℝ) :
    Finset.univ.filter (fun i : Fin N ↦ c < f i) =
      Finset.univ.filter (fun i : Fin N ↦
        i.val < (Finset.univ.filter fun j : Fin N ↦ c < f j).card) := by
  let S := Finset.univ.filter fun i : Fin N ↦ c < f i
  let L := Finset.univ.filter fun i : Fin N ↦ i.val < S.card
  have hSL : S ⊆ L := by
    intro i hi
    simp only [S, L, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hsub : Finset.univ.filter (fun j : Fin N ↦ j.val < i.val + 1) ⊆ S := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hi (hf (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hj)))
    have hle := Finset.card_le_card hsub
    rw [card_filter_lt (Nat.succ_le_of_lt i.isLt)] at hle
    exact hle
  have hSN : S.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hcardL : L.card = S.card := card_filter_lt hSN
  exact Finset.eq_of_subset_of_card_le hSL (le_of_eq hcardL)

private lemma sum_interval_telescope {r : ℕ} (s : Fin (r + 1) → ℝ)
    {a b : Fin (r + 1)} (hab : a ≤ b) :
    (∑ m : Fin r, if a.val ≤ m.val ∧ m.val < b.val then s m.succ - s m.castSucc else 0) =
      s b - s a := by
  have h1 :
      (∑ m : Fin r, if a.val ≤ m.val ∧ m.val < b.val then s m.succ - s m.castSucc else 0) =
        ∑ m ∈ Finset.Ico a.val b.val,
          (if hm : m < r then s ⟨m + 1, Nat.succ_lt_succ hm⟩ - s ⟨m, Nat.lt_succ_of_lt hm⟩
            else 0) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (m : Fin r) _ ↦ m.val)
      (fun m hm ↦ Finset.mem_Ico.mpr (by simpa using hm))
      (fun m₁ _ m₂ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
      (fun m _ ↦ by simp only [m.isLt, ↓reduceDIte]; rfl)
    obtain ⟨hma, hmb⟩ := Finset.mem_Ico.mp hm
    exact ⟨⟨m, lt_of_lt_of_le hmb (Nat.le_of_lt_succ b.isLt)⟩, by simp [hma, hmb], rfl⟩
  rw [h1]
  have h2 :
      ∑ m ∈ Finset.Ico a.val b.val,
        (if hm : m < r then s ⟨m + 1, Nat.succ_lt_succ hm⟩ - s ⟨m, Nat.lt_succ_of_lt hm⟩ else 0) =
      ∑ m ∈ Finset.Ico a.val b.val,
        ((if h : m + 1 < r + 1 then s ⟨m + 1, h⟩ else 0) -
          (if h : m < r + 1 then s ⟨m, h⟩ else 0)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmr : m < r := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 (Nat.le_of_lt_succ b.isLt)
    simp [hmr, Nat.succ_lt_succ hmr, Nat.lt_succ_of_lt hmr]
  rw [h2, Finset.sum_Ico_sub (fun m ↦ if h : m < r + 1 then s ⟨m, h⟩ else 0) hab]
  simp [a.isLt, b.isLt]

/-- For simultaneously diagonalizable symmetric operators `X` and `Y`, the alignment linear program
is exact: $\upsilon_k(X, Y) = \sigma_k(X + Y)$ for all $k \le N$ (Alhejji 2025, Section 3.3). -/
theorem lpOptVal_eq_topEigSum_add_of_common_basis {ι : Type*} [Fintype ι]
    {X Y : E →ₗ[𝕜] E} (hX : X.IsSymmetric) (hY : Y.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N)
    (e : OrthonormalBasis ι 𝕜 E) (α β : ι → ℝ)
    (hXe : ∀ p, X (e p) = (α p : 𝕜) • e p)
    (hYe : ∀ p, Y (e p) = (β p : 𝕜) • e p)
    (σX σY : Fin N ≃ ι)
    (bX bY : OrthonormalBasis (Fin N) 𝕜 E)
    (hbX : bX = e.reindex σX.symm) (hbY : bY = e.reindex σY.symm)
    (hα : ∀ i, α (σX i) = hX.eigenvalues hN i)
    (hβ : ∀ j, β (σY j) = hY.eigenvalues hN j)
    {k : ℕ} (hk : k ≤ N) :
    lpOptVal hX hY hN bX bY k = topEigSum (hX.add hY) hN k := by
  classical
  have hXbX : ∀ i : Fin N, X (bX i) = ((hX.eigenvalues hN i : ℝ) : 𝕜) • bX i := fun i ↦ by
    rw [hbX, OrthonormalBasis.reindex_apply, Equiv.symm_symm, hXe (σX i), hα i]
  have hYbY : ∀ j : Fin N, Y (bY j) = ((hY.eigenvalues hN j : ℝ) : 𝕜) • bY j := fun j ↦ by
    rw [hbY, OrthonormalBasis.reindex_apply, Equiv.symm_symm, hYe (σY j), hβ j]
  refine le_antisymm ?_ (topEigSum_add_le_lpOptVal hX hY hN bX bY hXbX hYbY hk)
  rw [lpOptVal_def]
  have hne : {v : ℝ | ∃ wX wY, IsLPFeasible hN bX bY k wX wY ∧
      v = lpObjective hX hY hN wX wY}.Nonempty :=
    ⟨_, _, _, isLPFeasible_of_orthonormalBasis hN hk bX bY ((hX.add hY).eigenvectorBasis hN), rfl⟩
  refine csSup_le hne ?_
  rintro v ⟨wX, wY, hfeas, rfl⟩
  obtain ⟨hbnd, ⟨hsumX, hsumY⟩, halign⟩ := hfeas
  -- Case k = 0
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hwX0 : ∀ i : Fin N, wX i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hbnd j).1).mp (by simpa using hsumX) i
        (Finset.mem_univ i)
    have hwY0 : ∀ i : Fin N, wY i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hbnd j).2.2.1).mp (by simpa using hsumY) i
        (Finset.mem_univ i)
    simp [lpObjective_def, hwX0, hwY0]
  -- Case k = N
  rcases eq_or_lt_of_le hk with hkN | hklt
  · subst hkN
    have hwX1 : ∀ i : Fin k, wX i = 1 := by
      have h0 : ∑ i : Fin k, (1 - wX i) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, hsumX, sub_self]
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hbnd j).2.1).mp
        h0 i (Finset.mem_univ i)
      linarith
    have hwY1 : ∀ i : Fin k, wY i = 1 := by
      have h0 : ∑ i : Fin k, (1 - wY i) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, hsumY, sub_self]
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hbnd j).2.2.2).mp
        h0 i (Finset.mem_univ i)
      linarith
    rw [lpObjective_def, topEigSum_eq_sum_filter]
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.val < k) = Finset.univ := by
      ext j
      simp
    rw [hfilt]
    simp_rw [hwX1, hwY1, one_mul]
    rw [sum_eigenvalues_eq_re_trace hX hN, sum_eigenvalues_eq_re_trace hY hN,
      sum_eigenvalues_eq_re_trace (hX.add hY) hN, map_add, map_add]
  -- Main case: 1 ≤ k < N
  have hXYe : ∀ p : ι, (X + Y) (e p) = ((α p + β p : ℝ) : 𝕜) • e p := fun p ↦ by
    rw [LinearMap.add_apply, hXe p, hYe p, RCLike.ofReal_add, add_smul]
  have hXYeig : (hX.add hY).eigenvalues hN = TauCeti.decSort ((fun p ↦ α p + β p) ∘ σX) :=
    eigenvalues_eq_decSort_of_diag (hX.add hY) hN e (fun p ↦ α p + β p) hXYe σX
  obtain ⟨π, hπ⟩ := TauCeti.exists_perm_decSort ((fun p ↦ α p + β p) ∘ σX)
  let τ : Fin N ≃ ι := π.trans σX
  have hτ : ∀ j : Fin N, (hX.add hY).eigenvalues hN j = α (τ j) + β (τ j) := fun j ↦ by
    rw [hXYeig]
    exact congrFun hπ j
  let Tstar : Finset ι := (Finset.univ.filter fun j : Fin N ↦ j.val < k).image τ
  let j₀ : Fin N := ⟨k - 1, by omega⟩
  let t : ℝ := (hX.add hY).eigenvalues hN j₀
  have hTstar_card : Tstar.card = k := by
    rw [Finset.card_image_of_injective _ τ.injective, card_filter_lt hk]
  have hTstar_sum : ∑ p ∈ Tstar, (α p + β p) = topEigSum (hX.add hY) hN k := by
    rw [topEigSum_eq_sum_filter, Finset.sum_image (fun _ _ _ _ h ↦ τ.injective h)]
    exact Finset.sum_congr rfl fun j _ ↦ (hτ j).symm
  have hTstar_ge : ∀ p ∈ Tstar, t ≤ α p + β p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [← hτ j]
    exact (hX.add hY).eigenvalues_antitone hN (Fin.mk_le_mk.mpr (by omega))
  have hTstar_le : ∀ p ∉ Tstar, α p + β p ≤ t := by
    intro p hp
    have hj_ge : k ≤ (τ.symm p).val := by
      by_contra hlt
      exact hp (Finset.mem_image.mpr ⟨τ.symm p, by simp [Nat.lt_of_not_ge hlt],
        τ.apply_symm_apply p⟩)
    have hval : α p + β p = (hX.add hY).eigenvalues hN (τ.symm p) := by
      simpa using (hτ (τ.symm p)).symm
    rw [hval]
    have hle : j₀ ≤ τ.symm p := Fin.mk_le_mk.mpr (Nat.le_trans (Nat.sub_le k 1) hj_ge)
    exact (hX.add hY).eigenvalues_antitone hN hle
  -- Build the sorted threshold grid S containing α p, t - β p, A, B
  have hι_ne : (Finset.univ : Finset ι).Nonempty := ⟨τ j₀, Finset.mem_univ _⟩
  let S₀ : Finset ℝ := Finset.univ.image α ∪ Finset.univ.image (fun p ↦ t - β p)
  have hS₀_ne : S₀.Nonempty := (hι_ne.image α).mono Finset.subset_union_left
  let A : ℝ := S₀.min' hS₀_ne - 1
  let B : ℝ := S₀.max' hS₀_ne + 1
  have hA_lt : ∀ x ∈ S₀, A < x := fun x hx ↦ by linarith [Finset.min'_le S₀ x hx]
  have hB_gt : ∀ x ∈ S₀, x < B := fun x hx ↦ by linarith [Finset.le_max' S₀ x hx]
  have hAB : A < B := by
    obtain ⟨x, hx⟩ := hS₀_ne
    exact lt_trans (hA_lt x hx) (hB_gt x hx)
  let S : Finset ℝ := insert A (insert B S₀)
  have hA_mem : A ∈ S := Finset.mem_insert_self A _
  have hB_mem : B ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self B _)
  have hα_mem : ∀ p : ι, α p ∈ S := fun p ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem α (Finset.mem_univ p))))
  have hβ_mem : ∀ p : ι, t - β p ∈ S := fun p ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p ↦ t - β p) (Finset.mem_univ p))))
  have hA_min : ∀ x ∈ S, A ≤ x := by
    intro x hx
    simp only [S, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact le_rfl
    · exact le_of_lt hAB
    · exact le_of_lt (hA_lt x hx)
  have hB_max : ∀ x ∈ S, x ≤ B := by
    intro x hx
    simp only [S, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact le_of_lt hAB
    · exact le_rfl
    · exact le_of_lt (hB_gt x hx)
  have hScard2 : 2 ≤ S.card := by
    have hsub : ({A, B} : Finset ℝ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hA_mem
      · exact hB_mem
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (ne_of_lt hAB)] at this
    exact this
  let r : ℕ := S.card - 1
  have hr_eq : S.card = r + 1 := by omega
  let s : Fin (r + 1) ↪o ℝ := S.orderEmbOfFin hr_eq
  have hs_mem : ∀ j : Fin (r + 1), s j ∈ S := fun j ↦ Finset.orderEmbOfFin_mem S hr_eq j
  have hs_surj : ∀ x ∈ S, ∃ j : Fin (r + 1), s j = x := fun x hx ↦ by
    have : x ∈ Set.range s := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  have hs0 : s 0 = A := by
    obtain ⟨j, hj⟩ := hs_surj A hA_mem
    exact le_antisymm (hj ▸ s.monotone (Fin.zero_le j)) (hA_min (s 0) (hs_mem 0))
  have hsLast : s (Fin.last r) = B := by
    obtain ⟨j, hj⟩ := hs_surj B hB_mem
    exact le_antisymm (hB_max (s (Fin.last r)) (hs_mem (Fin.last r)))
      (hj ▸ s.monotone (Fin.le_last j))
  let mid : Fin r → ℝ := fun m ↦ (s m.castSucc + s m.succ) / 2
  let Δ : Fin r → ℝ := fun m ↦ s m.succ - s m.castSucc
  have hstep : ∀ m : Fin r, s m.castSucc < s m.succ := fun m ↦
    s.strictMono (Fin.castSucc_lt_succ (i := m))
  have hΔ_pos : ∀ m : Fin r, 0 < Δ m := fun m ↦ sub_pos.mpr (hstep m)
  have hmid_gt : ∀ m : Fin r, s m.castSucc < mid m := fun m ↦ by
    dsimp only [mid]; linarith [hstep m]
  have hmid_lt : ∀ m : Fin r, mid m < s m.succ := fun m ↦ by
    dsimp only [mid]; linarith [hstep m]
  have hmid_lt_iff : ∀ (m : Fin r) (j : Fin (r + 1)), mid m < s j ↔ m.val < j.val := by
    intro m j
    constructor
    · intro h
      by_contra hle
      have hj : j ≤ m.castSucc := Fin.le_def.mpr (by simp; omega)
      linarith [s.monotone hj, hmid_gt m]
    · intro h
      have hj : m.succ ≤ j := Fin.le_def.mpr (by simp; omega)
      linarith [s.monotone hj, hmid_lt m]
  have hlt_mid_iff : ∀ (m : Fin r) (j : Fin (r + 1)), s j < mid m ↔ j.val ≤ m.val := by
    intro m j
    constructor
    · intro h
      by_contra hgt
      have hj : m.succ ≤ j := Fin.le_def.mpr (by simp; omega)
      linarith [s.monotone hj, hmid_lt m]
    · intro h
      have hj : j ≤ m.castSucc := Fin.le_def.mpr (by simp; omega)
      linarith [s.monotone hj, hmid_gt m]
  -- Per-interval inequality
  have hinter : ∀ m : Fin r,
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ mid m < hX.eigenvalues hN i), wX i) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ t - mid m < hY.eigenvalues hN j), wY j) ≤
        (k : ℝ) + ((Finset.univ.filter fun p : ι ↦ mid m < α p ∧ t - mid m < β p).card : ℝ) := by
    intro m
    let Fx := Finset.univ.filter fun i : Fin N ↦ mid m < hX.eigenvalues hN i
    let Fy := Finset.univ.filter fun j : Fin N ↦ t - mid m < hY.eigenvalues hN j
    let ℓx := Fx.card
    let ℓy := Fy.card
    have hFx_eq : Fx = Finset.univ.filter (fun i : Fin N ↦ i.val < ℓx) :=
      filter_antitone_eq_lt_card (hX.eigenvalues_antitone hN) (mid m)
    have hFy_eq : Fy = Finset.univ.filter (fun j : Fin N ↦ j.val < ℓy) :=
      filter_antitone_eq_lt_card (hY.eigenvalues_antitone hN) (t - mid m)
    change (∑ i ∈ Fx, wX i) + (∑ j ∈ Fy, wY j) ≤ _
    rcases Nat.eq_zero_or_pos ℓx with hℓx0 | hℓx_pos
    · have hFx0 : Fx = ∅ := Finset.card_eq_zero.mp hℓx0
      have hYle : ∑ j ∈ Fy, wY j ≤ k := by
        rw [← hsumY]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
          (hbnd j).2.2.1
      rw [hFx0, Finset.sum_empty, zero_add]
      linarith [Nat.cast_nonneg (α := ℝ)
        (Finset.univ.filter fun p : ι ↦ mid m < α p ∧ t - mid m < β p).card]
    rcases Nat.eq_zero_or_pos ℓy with hℓy0 | hℓy_pos
    · have hFy0 : Fy = ∅ := Finset.card_eq_zero.mp hℓy0
      have hXle : ∑ i ∈ Fx, wX i ≤ k := by
        rw [← hsumX]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ (hbnd i).1
      rw [hFy0, Finset.sum_empty, add_zero]
      linarith [Nat.cast_nonneg (α := ℝ)
        (Finset.univ.filter fun p : ι ↦ mid m < α p ∧ t - mid m < β p).card]
    have hℓx_le : ℓx ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ Fx
    have hℓy_le : ℓy ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ Fy
    have hal := halign ℓx ℓy hℓx_pos hℓx_le hℓy_pos hℓy_le
    have hsum_eq : (∑ i ∈ Fx, wX i) + (∑ j ∈ Fy, wY j) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < ℓx), wX i) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < ℓy), wY j) := by
      rw [hFx_eq, hFy_eq]
    rw [hsum_eq]
    refine le_trans hal ?_
    let P := basisSubsetProj bX Fx + basisSubsetProj bY Fy
    have hP : P.IsSymmetric :=
      (isSymmetric_basisSubsetProj bX Fx).add (isSymmetric_basisSubsetProj bY Fy)
    have hP_congr :
        topEigSum
          ((isSymmetric_basisSubsetProj bX (Finset.univ.filter fun i : Fin N ↦ i.val < ℓx)).add
            (isSymmetric_basisSubsetProj bY (Finset.univ.filter fun i : Fin N ↦ i.val < ℓy)))
          hN k = topEigSum hP hN k := by
      refine topEigSum_congr ?_ _ hP hN k
      rw [← hFx_eq, ← hFy_eq]
    rw [hP_congr]
    let c : ι → ℝ := fun p ↦
      (if mid m < α p then (1 : ℝ) else 0) + (if t - mid m < β p then (1 : ℝ) else 0)
    have hPe : ∀ p : ι, P (e p) = (c p : 𝕜) • e p := by
      intro p
      have hbXp : e p = bX (σX.symm p) := by
        rw [hbX, OrthonormalBasis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      have hbYp : e p = bY (σY.symm p) := by
        rw [hbY, OrthonormalBasis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      have h1 : basisSubsetProj bX Fx (e p) =
          ((if mid m < α p then (1 : ℝ) else 0) : 𝕜) • e p := by
        conv_lhs => rw [hbXp]
        rw [basisSubsetProj_eq_diagOp, diagOp_apply_basis, ← hbXp]
        have hiff : σX.symm p ∈ Fx ↔ mid m < α p := by
          simp only [Fx, Finset.mem_filter, Finset.mem_univ, true_and, ← hα (σX.symm p),
            Equiv.apply_symm_apply]
        simp [hiff]
      have h2 : basisSubsetProj bY Fy (e p) =
          ((if t - mid m < β p then (1 : ℝ) else 0) : 𝕜) • e p := by
        conv_lhs => rw [hbYp]
        rw [basisSubsetProj_eq_diagOp, diagOp_apply_basis, ← hbYp]
        have hiff : σY.symm p ∈ Fy ↔ t - mid m < β p := by
          simp only [Fy, Finset.mem_filter, Finset.mem_univ, true_and, ← hβ (σY.symm p),
            Equiv.apply_symm_apply]
        simp [hiff]
      rw [LinearMap.add_apply, h1, h2, ← add_smul]
      dsimp only [c]
      split_ifs <;> simp
    have hPeig : hP.eigenvalues hN = TauCeti.decSort (c ∘ σX) :=
      eigenvalues_eq_decSort_of_diag hP hN e c hPe σX
    obtain ⟨ρ, hρ⟩ := TauCeti.exists_perm_decSort (c ∘ σX)
    let γ : Fin N ≃ ι := ρ.trans σX
    have hγ : ∀ j : Fin N, hP.eigenvalues hN j = c (γ j) := fun j ↦ by
      rw [hPeig]
      exact congrFun hρ j
    let U : Finset ι := (Finset.univ.filter fun j : Fin N ↦ j.val < k).image γ
    have hUcard : U.card = k := by
      rw [Finset.card_image_of_injective _ γ.injective, card_filter_lt hk]
    have htopU : topEigSum hP hN k = ∑ p ∈ U, c p := by
      rw [topEigSum_eq_sum_filter, Finset.sum_image (fun _ _ _ _ h ↦ γ.injective h)]
      exact Finset.sum_congr rfl fun j _ ↦ hγ j
    rw [htopU]
    calc
      ∑ p ∈ U, c p
          ≤ ∑ p ∈ U, ((1 : ℝ) + if mid m < α p ∧ t - mid m < β p then 1 else 0) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        by_cases h1 : mid m < α p <;> by_cases h2 : t - mid m < β p <;>
          simp [c, h1, h2]
      _ = (U.card : ℝ) + ∑ p ∈ U, (if mid m < α p ∧ t - mid m < β p then (1 : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (k : ℝ) + ∑ p : ι, (if mid m < α p ∧ t - mid m < β p then (1 : ℝ) else 0) := by
        rw [hUcard]
        refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
          fun p _ _ ↦ ?_)
        split_ifs <;> norm_num
      _ = (k : ℝ) + ((Finset.univ.filter fun p : ι ↦ mid m < α p ∧ t - mid m < β p).card : ℝ) := by
        rw [Finset.sum_boole]
  -- Multiply by Δ m > 0 and sum over m : Fin r
  have hsum_ineq :
      ∑ m : Fin r, Δ m *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ mid m < hX.eigenvalues hN i), wX i) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ t - mid m < hY.eigenvalues hN j), wY j)) ≤
      ∑ m : Fin r, Δ m *
        ((k : ℝ) + ((Finset.univ.filter fun p : ι ↦ mid m < α p ∧ t - mid m < β p).card : ℝ)) :=
    Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hinter m) (le_of_lt (hΔ_pos m))
  -- Evaluate LHS and RHS by telescoping
  have hΔ_sum : ∑ m : Fin r, Δ m = B - A := by
    have := sum_interval_telescope (fun j ↦ s j) (Fin.zero_le (Fin.last r))
    rw [hs0, hsLast] at this
    simpa [Δ, Fin.isLt] using this
  have hteleX : ∀ i : Fin N,
      (∑ m : Fin r, if mid m < hX.eigenvalues hN i then Δ m else 0) =
        hX.eigenvalues hN i - A := by
    intro i
    obtain ⟨j, hj⟩ := hs_surj (hX.eigenvalues hN i) (by rw [← hα i]; exact hα_mem (σX i))
    have hcond : ∀ m : Fin r,
        (mid m < hX.eigenvalues hN i) ↔ ((0 : Fin (r + 1)).val ≤ m.val ∧ m.val < j.val) := by
      intro m
      rw [← hj, hmid_lt_iff]
      simp
    simp_rw [hcond]
    have := sum_interval_telescope (fun q ↦ s q) (Fin.zero_le j)
    rw [hs0, hj] at this
    exact this
  have hteleY : ∀ j : Fin N,
      (∑ m : Fin r, if t - mid m < hY.eigenvalues hN j then Δ m else 0) =
        hY.eigenvalues hN j + B - t := by
    intro j
    obtain ⟨q, hq⟩ := hs_surj (t - hY.eigenvalues hN j) (by rw [← hβ j]; exact hβ_mem (σY j))
    have hcond : ∀ m : Fin r,
        (t - mid m < hY.eigenvalues hN j) ↔ (q.val ≤ m.val ∧ m.val < (Fin.last r).val) := by
      intro m
      have h1 : t - mid m < hY.eigenvalues hN j ↔ t - hY.eigenvalues hN j < mid m :=
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [h1, ← hq, hlt_mid_iff]
      simp [m.isLt]
    simp_rw [hcond]
    have := sum_interval_telescope (fun p ↦ s p) (Fin.le_last q)
    rw [hsLast, hq] at this
    linarith
  have hLHS :
      ∑ m : Fin r, Δ m *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ mid m < hX.eigenvalues hN i), wX i) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ t - mid m < hY.eigenvalues hN j), wY j)) =
      lpObjective hX hY hN wX wY + (k : ℝ) * (B - A - t) := by
    have h1 : ∀ m : Fin r,
        Δ m * ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ mid m < hX.eigenvalues hN i), wX i) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ t - mid m < hY.eigenvalues hN j), wY j)) =
        (∑ i : Fin N, wX i * (if mid m < hX.eigenvalues hN i then Δ m else 0)) +
          (∑ j : Fin N, wY j * (if t - mid m < hY.eigenvalues hN j then Δ m else 0)) := by
      intro m
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib]
    have hswap :
        (∑ m : Fin r, ∑ i : Fin N, wX i * (if mid m < hX.eigenvalues hN i then Δ m else 0)) +
          (∑ m : Fin r, ∑ j : Fin N,
            wY j * (if t - mid m < hY.eigenvalues hN j then Δ m else 0)) =
        (∑ i : Fin N, ∑ m : Fin r, wX i * (if mid m < hX.eigenvalues hN i then Δ m else 0)) +
          (∑ j : Fin N, ∑ m : Fin r,
            wY j * (if t - mid m < hY.eigenvalues hN j then Δ m else 0)) := by
      congr 1 <;> rw [Finset.sum_comm]
    rw [hswap]
    simp_rw [← Finset.mul_sum, hteleX, hteleY]
    have hXpart : ∑ i : Fin N, wX i * (hX.eigenvalues hN i - A) =
        (∑ i : Fin N, wX i * hX.eigenvalues hN i) - (k : ℝ) * A := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumX]
    have hYpart : ∑ j : Fin N, wY j * (hY.eigenvalues hN j + B - t) =
        (∑ j : Fin N, wY j * hY.eigenvalues hN j) + (k : ℝ) * (B - t) := by
      have hrew : ∀ j : Fin N,
          wY j * (hY.eigenvalues hN j + B - t) =
            wY j * hY.eigenvalues hN j + wY j * (B - t) := fun j ↦ by ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hsumY]
    rw [hXpart, hYpart, lpObjective_def]
    ring
  have htelePair : ∀ p : ι,
      (∑ m : Fin r, if mid m < α p ∧ t - mid m < β p then Δ m else 0) =
        if p ∈ Tstar then α p + β p - t else 0 := by
    intro p
    obtain ⟨a, ha⟩ := hs_surj (t - β p) (hβ_mem p)
    obtain ⟨b, hb⟩ := hs_surj (α p) (hα_mem p)
    have hcond : ∀ m : Fin r,
        (mid m < α p ∧ t - mid m < β p) ↔ (a.val ≤ m.val ∧ m.val < b.val) := by
      intro m
      have h1 : t - mid m < β p ↔ t - β p < mid m := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [h1, ← ha, ← hb, hmid_lt_iff, hlt_mid_iff, and_comm]
    simp_rw [hcond]
    by_cases hp : p ∈ Tstar
    · simp only [hp, ↓reduceIte]
      have hab : a ≤ b := by
        have hle : t - β p ≤ α p := by linarith [hTstar_ge p hp]
        rw [← ha, ← hb] at hle
        exact s.le_iff_le.mp hle
      have := sum_interval_telescope (fun q ↦ s q) hab
      rw [ha, hb] at this
      linarith
    · simp only [hp, ↓reduceIte]
      have hba : b ≤ a := by
        have hle : α p ≤ t - β p := by linarith [hTstar_le p hp]
        rw [← ha, ← hb] at hle
        exact s.le_iff_le.mp hle
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hnot : ¬ (a.val ≤ m.val ∧ m.val < b.val) := by
        have : b.val ≤ a.val := hba
        omega
      simp [hnot]
  have hRHS :
      ∑ m : Fin r, Δ m *
        ((k : ℝ) + ((Finset.univ.filter fun p : ι ↦ mid m < α p ∧ t - mid m < β p).card : ℝ)) =
      (k : ℝ) * (B - A - t) + topEigSum (hX.add hY) hN k := by
    have h1 : ∀ m : Fin r,
        Δ m * ((k : ℝ) +
          ((Finset.univ.filter fun p : ι ↦ mid m < α p ∧ t - mid m < β p).card : ℝ)) =
        (k : ℝ) * Δ m + ∑ p : ι, (if mid m < α p ∧ t - mid m < β p then Δ m else 0) := by
      intro m
      rw [mul_add, mul_comm (Δ m) (k : ℝ), ← Finset.sum_boole, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hΔ_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [htelePair, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun p : ι ↦ p ∈ Tstar) = Tstar := by ext p; simp
    rw [hfilt, Finset.sum_sub_distrib, Finset.sum_const, hTstar_card, nsmul_eq_mul, hTstar_sum]
    ring
  rw [hLHS, hRHS] at hsum_ineq
  linarith

end AlignmentLP

/-! ### 4. Downward-Closed Eigenbasis Ordering & Section 2 Reduction -/

section Section2Reduction

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {d : Fin n → ℕ}

private noncomputable def eigOrderKey
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive)
    (p : ∀ i : Fin n, Fin (d i)) :
    OrderDual ℝ ×ₗ ℕ :=
  toLex (OrderDual.toDual (tensorEigVec (fun i ↦ (hA i).isSymmetric) p),
    ∑ i : Fin n, (p i : ℕ))

private lemma eigOrderKey_strictMono
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive) :
    StrictMono (eigOrderKey hA) := by
  intro p q hpq
  have hle : p ≤ q := le_of_lt hpq
  have hne : p ≠ q := ne_of_lt hpq
  have heig : tensorEigVec (fun i ↦ (hA i).isSymmetric) q ≤
      tensorEigVec (fun i ↦ (hA i).isSymmetric) p :=
    antitone_tensorEigVec hA hle
  rcases lt_or_eq_of_le heig with hlt | heq
  · exact Prod.Lex.left _ _ hlt
  · have hex : ∃ i : Fin n, (p i : ℕ) < (q i : ℕ) := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i ↦ Fin.ext (le_antisymm (hle i) (hall i)))
    obtain ⟨i₀, hi₀⟩ := hex
    have hsum : ∑ i : Fin n, (p i : ℕ) < ∑ i : Fin n, (q i : ℕ) :=
      Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    rw [eigOrderKey, eigOrderKey, heq]
    exact Prod.Lex.right _ hsum

/-- Linear ordering of the product index set $\prod_{i=1}^n \mathrm{Fin}(d_i)$ sorting
`tensorEigVec` in nonincreasing order while respecting the coordinatewise product order. -/
noncomputable def downwardEigenOrder
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive) :
    Fin (∏ i : Fin n, d i) ≃ (∀ i : Fin n, Fin (d i)) :=
  let e₀ : Fin (∏ i : Fin n, d i) ≃ (∀ i : Fin n, Fin (d i)) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  (Tuple.sort (eigOrderKey hA ∘ e₀)).trans e₀

/-- The leading $\ell$ product indices under `downwardEigenOrder hA`. -/
noncomputable def topDownwardSet
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive) (ℓ : ℕ) :
    Finset (∀ i : Fin n, Fin (d i)) :=
  Finset.univ.filter fun p ↦ ((downwardEigenOrder hA).symm p : ℕ) < ℓ

theorem topDownwardSet_def
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive) (ℓ : ℕ) :
    topDownwardSet hA ℓ =
      Finset.univ.filter fun p ↦ ((downwardEigenOrder hA).symm p : ℕ) < ℓ := by
  rfl

/-- `tensorEigVec` composed with `downwardEigenOrder hA` is antitone. -/
theorem antitone_tensorEigVec_comp_downwardEigenOrder
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive) :
    Antitone (tensorEigVec (fun i ↦ (hA i).isSymmetric) ∘ downwardEigenOrder hA) := by
  intro a b hab
  have hmono : Monotone (eigOrderKey hA ∘ downwardEigenOrder hA) := by
    simpa [downwardEigenOrder, Function.comp_assoc] using
      Tuple.monotone_sort (eigOrderKey hA ∘ (Fintype.equivFinOfCardEq (by simp)).symm)
  have hkey := hmono hab
  rw [Prod.Lex.le_iff] at hkey
  rcases hkey with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq.symm

/-- Every prefix `topDownwardSet hA ℓ` is downward closed in the coordinatewise product order. -/
theorem isLowerSet_topDownwardSet
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive) (ℓ : ℕ) :
    IsLowerSet (topDownwardSet hA ℓ : Set (∀ i : Fin n, Fin (d i))) := by
  intro q p hpq hq
  simp only [Finset.mem_coe, topDownwardSet_def, Finset.mem_filter, Finset.mem_univ,
    true_and] at hq ⊢
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact hq
  · have hmono : Monotone (eigOrderKey hA ∘ downwardEigenOrder hA) := by
      simpa [downwardEigenOrder, Function.comp_assoc] using
        Tuple.monotone_sort (eigOrderKey hA ∘ (Fintype.equivFinOfCardEq (by simp)).symm)
    have hkey : eigOrderKey hA p < eigOrderKey hA q := eigOrderKey_strictMono hA hlt
    have hab : (downwardEigenOrder hA).symm p < (downwardEigenOrder hA).symm q := by
      by_contra hge
      have := hmono (not_lt.mp hge)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      exact not_lt_of_ge this hkey
    exact lt_trans hab hq

private lemma piTensorProductMap_sortedOp_stdProdBasis
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsSymmetric) (p : ∀ i : Fin n, Fin (d i)) :
    PiTensorProduct.map (fun i ↦ sortedOp (hA i)) (stdProdBasis 𝕜 d p) =
      ((tensorEigVec hA p : ℝ) : 𝕜) • stdProdBasis 𝕜 d p := by
  rw [stdProdBasis_apply, PiTensorProduct.map_tprod]
  have hfun : (fun i : Fin n ↦ sortedOp (hA i) (EuclideanSpace.basisFun (Fin (d i)) 𝕜 (p i))) =
      fun i ↦ (((hA i).eigenvalues finrank_euclideanSpace_fin (p i) : ℝ) : 𝕜) •
        EuclideanSpace.basisFun (Fin (d i)) 𝕜 (p i) :=
    funext fun i ↦ sortedOp_apply_basisFun (hA i) (p i)
  rw [hfun, MultilinearMap.map_smul_univ, tensorEigVec_def, RCLike.ofReal_prod]
  simp only [RingHom.id_apply]

/-- Both `PiTensorProduct.map A` and `PiTensorProduct.map (fun i ↦ sortedOp (hA i).isSymmetric)`
have eigenvalues equal to `tensorEigVec _ ∘ downwardEigenOrder hA`. -/
theorem eigenvalues_piTensorProductMap_eq_sorted
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive) :
    (isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hA i).isSymmetric).eigenvalues
        (finrank_tensorSpace 𝕜 d) =
      tensorEigVec (fun i ↦ (hA i).isSymmetric) ∘ downwardEigenOrder hA ∧
    (isSymmetric_piTensorProductMap 𝕜 d fun i ↦ isSymmetric_sortedOp (hA i).isSymmetric).eigenvalues
        (finrank_tensorSpace 𝕜 d) =
      tensorEigVec (fun i ↦ (hA i).isSymmetric) ∘ downwardEigenOrder hA := by
  have hant := antitone_tensorEigVec_comp_downwardEigenOrder hA
  constructor
  · let b : ∀ i : Fin n, OrthonormalBasis (Fin (d i)) 𝕜 (EuclideanSpace 𝕜 (Fin (d i))) :=
      fun i ↦ (hA i).isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin
    let B := (prodOrthonormalBasis 𝕜 d b).reindex (downwardEigenOrder hA).symm
    refine (isSymmetric_piTensorProductMap 𝕜 d fun i ↦
      (hA i).isSymmetric).eigenvalues_eq_of_eigenbasis
      (finrank_tensorSpace 𝕜 d) B hant fun j ↦ ?_
    simp only [B, OrthonormalBasis.reindex_apply, Equiv.symm_symm, Function.comp_apply,
      tensorEigVec_def]
    exact piTensorProductMap_prodOrthonormalBasis 𝕜 d b
      (fun i ↦ (hA i).isSymmetric.eigenvalues finrank_euclideanSpace_fin)
      (fun i m ↦ (hA i).isSymmetric.apply_eigenvectorBasis finrank_euclideanSpace_fin m)
      (downwardEigenOrder hA j)
  · let B := (stdProdBasis 𝕜 d).reindex (downwardEigenOrder hA).symm
    refine (isSymmetric_piTensorProductMap 𝕜 d fun i ↦
      isSymmetric_sortedOp (hA i).isSymmetric).eigenvalues_eq_of_eigenbasis
      (finrank_tensorSpace 𝕜 d) B hant fun j ↦ ?_
    simp only [B, OrthonormalBasis.reindex_apply, Equiv.symm_symm, Function.comp_apply]
    exact piTensorProductMap_sortedOp_stdProdBasis (fun i ↦ (hA i).isSymmetric)
      (downwardEigenOrder hA j)

private lemma basisSubsetProj_reindex_filter {N : ℕ} {ι : Type*} [Fintype ι]
    (B : OrthonormalBasis ι 𝕜 (TensorSpace 𝕜 d)) (σ : Fin N ≃ ι) (ℓ : ℕ) :
    basisSubsetProj (B.reindex σ.symm) (Finset.univ.filter fun i : Fin N ↦ i.val < ℓ) =
      basisSubsetProj B (Finset.univ.filter fun p : ι ↦ (σ.symm p).val < ℓ) := by
  classical
  apply (B.reindex σ.symm).toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis, basisSubsetProj_eq_diagOp, basisSubsetProj_eq_diagOp,
    diagOp_apply_basis]
  have hB : (B.reindex σ.symm) i = B (σ i) := by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  rw [hB, diagOp_apply_basis]
  simp [Equiv.symm_apply_apply]

/-- Assuming majorization for sums of two downward-closed product-basis projectors, the eigenvalues
of $\bigotimes_i A_i + \bigotimes_i B_i$ are majorized by the eigenvalues of the sorted diagonal
rearrangement $\bigotimes_i A_i^\downarrow + \bigotimes_i B_i^\downarrow$. -/
theorem majorizedBy_tensor_add_sortedOp
    {A B : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive)
    (hB : ∀ i : Fin n, (B i).IsPositive)
    (hproj : ∀ (a b : ∀ i : Fin n,
        OrthonormalBasis (Fin (d i)) 𝕜 (EuclideanSpace 𝕜 (Fin (d i))))
      (ΩA ΩB : Finset (∀ i : Fin n, Fin (d i))),
      IsLowerSet (ΩA : Set (∀ i : Fin n, Fin (d i))) →
      IsLowerSet (ΩB : Set (∀ i : Fin n, Fin (d i))) →
      TauCeti.MajorizedBy
        (((isSymmetric_basisSubsetProj (prodOrthonormalBasis 𝕜 d a) ΩA).add
          (isSymmetric_basisSubsetProj (prodOrthonormalBasis 𝕜 d b) ΩB)).eigenvalues
            (finrank_tensorSpace 𝕜 d))
        (((isSymmetric_basisSubsetProj (stdProdBasis 𝕜 d) ΩA).add
          (isSymmetric_basisSubsetProj (stdProdBasis 𝕜 d) ΩB)).eigenvalues
            (finrank_tensorSpace 𝕜 d))) :
    TauCeti.MajorizedBy
      (((isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hA i).isSymmetric).add
        (isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hB i).isSymmetric)).eigenvalues
          (finrank_tensorSpace 𝕜 d))
      (((isSymmetric_piTensorProductMap 𝕜 d fun i ↦ isSymmetric_sortedOp (hA i).isSymmetric).add
        (isSymmetric_piTensorProductMap 𝕜 d fun i ↦
          isSymmetric_sortedOp (hB i).isSymmetric)).eigenvalues
          (finrank_tensorSpace 𝕜 d)) := by
  let hTA := isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hA i).isSymmetric
  let hTB := isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hB i).isSymmetric
  let hSA := isSymmetric_piTensorProductMap 𝕜 d fun i ↦ isSymmetric_sortedOp (hA i).isSymmetric
  let hSB := isSymmetric_piTensorProductMap 𝕜 d fun i ↦ isSymmetric_sortedOp (hB i).isSymmetric
  let hN := finrank_tensorSpace 𝕜 d
  have hAeig := eigenvalues_piTensorProductMap_eq_sorted hA
  have hBeig := eigenvalues_piTensorProductMap_eq_sorted hB
  have hAeq : hTA.eigenvalues hN = hSA.eigenvalues hN := hAeig.1.trans hAeig.2.symm
  have hBeq : hTB.eigenvalues hN = hSB.eigenvalues hN := hBeig.1.trans hBeig.2.symm
  rw [majorizedBy_eigenvalues_iff_topEigSum_le (hSA.add hSB) (hTA.add hTB) hN]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · let a : ∀ i : Fin n, OrthonormalBasis (Fin (d i)) 𝕜 (EuclideanSpace 𝕜 (Fin (d i))) :=
      fun i ↦ (hA i).isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin
    let b : ∀ i : Fin n, OrthonormalBasis (Fin (d i)) 𝕜 (EuclideanSpace 𝕜 (Fin (d i))) :=
      fun i ↦ (hB i).isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin
    let σA := downwardEigenOrder hA
    let σB := downwardEigenOrder hB
    let bA := (prodOrthonormalBasis 𝕜 d a).reindex σA.symm
    let bB := (prodOrthonormalBasis 𝕜 d b).reindex σB.symm
    let eA := (stdProdBasis 𝕜 d).reindex σA.symm
    let eB := (stdProdBasis 𝕜 d).reindex σB.symm
    have hTA_bA : ∀ j, PiTensorProduct.map A (bA j) = ((hTA.eigenvalues hN j : ℝ) : 𝕜) • bA j := by
      intro j
      rw [hAeig.1]
      simp only [bA, OrthonormalBasis.reindex_apply, Equiv.symm_symm, Function.comp_apply,
        tensorEigVec_def]
      exact piTensorProductMap_prodOrthonormalBasis 𝕜 d a
        (fun i ↦ (hA i).isSymmetric.eigenvalues finrank_euclideanSpace_fin)
        (fun i m ↦ (hA i).isSymmetric.apply_eigenvectorBasis finrank_euclideanSpace_fin m) (σA j)
    have hTB_bB : ∀ j, PiTensorProduct.map B (bB j) = ((hTB.eigenvalues hN j : ℝ) : 𝕜) • bB j := by
      intro j
      rw [hBeig.1]
      simp only [bB, OrthonormalBasis.reindex_apply, Equiv.symm_symm, Function.comp_apply,
        tensorEigVec_def]
      exact piTensorProductMap_prodOrthonormalBasis 𝕜 d b
        (fun i ↦ (hB i).isSymmetric.eigenvalues finrank_euclideanSpace_fin)
        (fun i m ↦ (hB i).isSymmetric.apply_eigenvectorBasis finrank_euclideanSpace_fin m) (σB j)
    have h1 : topEigSum (hTA.add hTB) hN k ≤ lpOptVal hTA hTB hN bA bB k :=
      topEigSum_add_le_lpOptVal hTA hTB hN bA bB hTA_bA hTB_bB hk
    have h2 : lpOptVal hSA hSB hN eA eB k = topEigSum (hSA.add hSB) hN k :=
      lpOptVal_eq_topEigSum_add_of_common_basis hSA hSB hN (stdProdBasis 𝕜 d)
        (tensorEigVec fun i ↦ (hA i).isSymmetric) (tensorEigVec fun i ↦ (hB i).isSymmetric)
        (piTensorProductMap_sortedOp_stdProdBasis fun i ↦ (hA i).isSymmetric)
        (piTensorProductMap_sortedOp_stdProdBasis fun i ↦ (hB i).isSymmetric)
        σA σB eA eB rfl rfl
        (fun j ↦ (congrFun hAeig.2 j).symm) (fun j ↦ (congrFun hBeig.2 j).symm) hk
    refine le_trans h1 (le_trans ?_ (le_of_eq h2))
    rw [lpOptVal_def, lpOptVal_def]
    have hne : {v : ℝ | ∃ wX wY, IsLPFeasible hN bA bB k wX wY ∧
        v = lpObjective hTA hTB hN wX wY}.Nonempty :=
      ⟨_, _, _, isLPFeasible_of_orthonormalBasis hN hk bA bB ((hTA.add hTB).eigenvectorBasis hN),
        rfl⟩
    refine csSup_le_csSup (bddAbove_lpObjective hSA hSB hN eA eB k) hne ?_
    rintro v ⟨wX, wY, ⟨hbnd, hsum, halign⟩, rfl⟩
    refine ⟨wX, wY, ⟨hbnd, hsum, fun ℓx ℓy hℓx1 hℓxN hℓy1 hℓyN ↦ ?_⟩, ?_⟩
    · refine le_trans (halign ℓx ℓy hℓx1 hℓxN hℓy1 hℓyN) ?_
      have hproj_ab := hproj a b (topDownwardSet hA ℓx) (topDownwardSet hB ℓy)
        (isLowerSet_topDownwardSet hA ℓx) (isLowerSet_topDownwardSet hB ℓy)
      have htop_le :=
        ((majorizedBy_eigenvalues_iff_topEigSum_le _ _ hN).mp hproj_ab).1 k hk
      have hL :
          topEigSum
            ((isSymmetric_basisSubsetProj bA
                (Finset.univ.filter fun i : Fin (∏ i, d i) ↦ i.val < ℓx)).add
              (isSymmetric_basisSubsetProj bB
                (Finset.univ.filter fun i : Fin (∏ i, d i) ↦ i.val < ℓy))) hN k =
          topEigSum
            ((isSymmetric_basisSubsetProj (prodOrthonormalBasis 𝕜 d a) (topDownwardSet hA ℓx)).add
              (isSymmetric_basisSubsetProj (prodOrthonormalBasis 𝕜 d b) (topDownwardSet hB ℓy)))
            hN k := by
        refine topEigSum_congr ?_ _ _ hN k
        rw [basisSubsetProj_reindex_filter (prodOrthonormalBasis 𝕜 d a) σA ℓx,
          basisSubsetProj_reindex_filter (prodOrthonormalBasis 𝕜 d b) σB ℓy,
          topDownwardSet_def, topDownwardSet_def]
      have hR :
          topEigSum
            ((isSymmetric_basisSubsetProj eA
                (Finset.univ.filter fun i : Fin (∏ i, d i) ↦ i.val < ℓx)).add
              (isSymmetric_basisSubsetProj eB
                (Finset.univ.filter fun i : Fin (∏ i, d i) ↦ i.val < ℓy))) hN k =
          topEigSum
            ((isSymmetric_basisSubsetProj (stdProdBasis 𝕜 d) (topDownwardSet hA ℓx)).add
              (isSymmetric_basisSubsetProj (stdProdBasis 𝕜 d) (topDownwardSet hB ℓy)))
            hN k := by
        refine topEigSum_congr ?_ _ _ hN k
        rw [basisSubsetProj_reindex_filter (stdProdBasis 𝕜 d) σA ℓx,
          basisSubsetProj_reindex_filter (stdProdBasis 𝕜 d) σB ℓy,
          topDownwardSet_def, topDownwardSet_def]
      rw [hL, hR]
      exact htop_le
    · simp only [lpObjective_def, hAeq, hBeq]
  · rw [map_add, map_add, map_add, map_add,
      ← sum_eigenvalues_eq_re_trace hTA hN, ← sum_eigenvalues_eq_re_trace hTB hN,
      ← sum_eigenvalues_eq_re_trace hSA hN, ← sum_eigenvalues_eq_re_trace hSB hN,
      hAeq, hBeq]

/-- Assuming majorization for sums of two downward-closed product-basis projectors, for any
bijection `e : Fin (∏ i, d i) ≃ (∀ i, Fin (d i))`, the eigenvalues of
$\bigotimes_i A_i + \bigotimes_i B_i$ are majorized by
$\bigotimes_i \lambda(A_i) + \bigotimes_i \lambda(B_i)$ reindexed by `e`. -/
theorem majorizedBy_tensor_add_tensorEigVec
    {A B : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive)
    (hB : ∀ i : Fin n, (B i).IsPositive)
    (hproj : ∀ (a b : ∀ i : Fin n,
        OrthonormalBasis (Fin (d i)) 𝕜 (EuclideanSpace 𝕜 (Fin (d i))))
      (ΩA ΩB : Finset (∀ i : Fin n, Fin (d i))),
      IsLowerSet (ΩA : Set (∀ i : Fin n, Fin (d i))) →
      IsLowerSet (ΩB : Set (∀ i : Fin n, Fin (d i))) →
      TauCeti.MajorizedBy
        (((isSymmetric_basisSubsetProj (prodOrthonormalBasis 𝕜 d a) ΩA).add
          (isSymmetric_basisSubsetProj (prodOrthonormalBasis 𝕜 d b) ΩB)).eigenvalues
            (finrank_tensorSpace 𝕜 d))
        (((isSymmetric_basisSubsetProj (stdProdBasis 𝕜 d) ΩA).add
          (isSymmetric_basisSubsetProj (stdProdBasis 𝕜 d) ΩB)).eigenvalues
            (finrank_tensorSpace 𝕜 d)))
    (e : Fin (∏ i : Fin n, d i) ≃ (∀ i : Fin n, Fin (d i))) :
    TauCeti.MajorizedBy
      (((isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hA i).isSymmetric).add
        (isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hB i).isSymmetric)).eigenvalues
          (finrank_tensorSpace 𝕜 d))
      ((fun p ↦ tensorEigVec (fun i ↦ (hA i).isSymmetric) p +
        tensorEigVec (fun i ↦ (hB i).isSymmetric) p) ∘ e) := by
  have hmaj := majorizedBy_tensor_add_sortedOp hA hB hproj
  let hSA := isSymmetric_piTensorProductMap 𝕜 d fun i ↦ isSymmetric_sortedOp (hA i).isSymmetric
  let hSB := isSymmetric_piTensorProductMap 𝕜 d fun i ↦ isSymmetric_sortedOp (hB i).isSymmetric
  let v : Fin (∏ i : Fin n, d i) → ℝ :=
    (fun p ↦ tensorEigVec (fun i ↦ (hA i).isSymmetric) p +
      tensorEigVec (fun i ↦ (hB i).isSymmetric) p) ∘ e
  have heig : (hSA.add hSB).eigenvalues (finrank_tensorSpace 𝕜 d) = TauCeti.decSort v := by
    refine eigenvalues_eq_decSort_of_diag (hSA.add hSB) (finrank_tensorSpace 𝕜 d)
      (stdProdBasis 𝕜 d) (fun p ↦ tensorEigVec (fun i ↦ (hA i).isSymmetric) p +
        tensorEigVec (fun i ↦ (hB i).isSymmetric) p) (fun p ↦ ?_) e
    rw [LinearMap.add_apply,
      piTensorProductMap_sortedOp_stdProdBasis (fun i ↦ (hA i).isSymmetric) p,
      piTensorProductMap_sortedOp_stdProdBasis (fun i ↦ (hB i).isSymmetric) p,
      RCLike.ofReal_add, add_smul]
  rw [heig] at hmaj
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq] at hmaj ⊢
  obtain ⟨hsub, hsum⟩ := hmaj
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort v
    rw [hσ] at hsub
    simpa [Function.comp_assoc] using hsub.comp_perm_right σ.symm
  · rwa [TauCeti.sum_decSort] at hsum

/-- Combined linear-programming reduction: majorization for sums of two downward-closed
product-basis projectors implies both the sorted-operator majorization and the tensor-eigenvalue
vector majorization for $\bigotimes_i A_i + \bigotimes_i B_i$. -/
theorem reduction_main_of_proj_majorization
    {A B : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive)
    (hB : ∀ i : Fin n, (B i).IsPositive)
    (hproj : ∀ (a b : ∀ i : Fin n,
        OrthonormalBasis (Fin (d i)) 𝕜 (EuclideanSpace 𝕜 (Fin (d i))))
      (ΩA ΩB : Finset (∀ i : Fin n, Fin (d i))),
      IsLowerSet (ΩA : Set (∀ i : Fin n, Fin (d i))) →
      IsLowerSet (ΩB : Set (∀ i : Fin n, Fin (d i))) →
      TauCeti.MajorizedBy
        (((isSymmetric_basisSubsetProj (prodOrthonormalBasis 𝕜 d a) ΩA).add
          (isSymmetric_basisSubsetProj (prodOrthonormalBasis 𝕜 d b) ΩB)).eigenvalues
            (finrank_tensorSpace 𝕜 d))
        (((isSymmetric_basisSubsetProj (stdProdBasis 𝕜 d) ΩA).add
          (isSymmetric_basisSubsetProj (stdProdBasis 𝕜 d) ΩB)).eigenvalues
            (finrank_tensorSpace 𝕜 d))) :
    TauCeti.MajorizedBy
      (((isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hA i).isSymmetric).add
        (isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hB i).isSymmetric)).eigenvalues
          (finrank_tensorSpace 𝕜 d))
      (((isSymmetric_piTensorProductMap 𝕜 d fun i ↦ isSymmetric_sortedOp (hA i).isSymmetric).add
        (isSymmetric_piTensorProductMap 𝕜 d fun i ↦
          isSymmetric_sortedOp (hB i).isSymmetric)).eigenvalues
          (finrank_tensorSpace 𝕜 d)) ∧
    ∀ e : Fin (∏ i : Fin n, d i) ≃ (∀ i : Fin n, Fin (d i)),
      TauCeti.MajorizedBy
        (((isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hA i).isSymmetric).add
          (isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hB i).isSymmetric)).eigenvalues
            (finrank_tensorSpace 𝕜 d))
        ((fun p ↦ tensorEigVec (fun i ↦ (hA i).isSymmetric) p +
          tensorEigVec (fun i ↦ (hB i).isSymmetric) p) ∘ e) :=
  ⟨majorizedBy_tensor_add_sortedOp hA hB hproj,
    fun e ↦ majorizedBy_tensor_add_tensorEigVec hA hB hproj e⟩

end Section2Reduction

end Papers.arxiv_2607_07913
