module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jahangir Cheshmavar,
"Adaptive resolution frames: A multilevel framework in Hilbert spaces",
arXiv:2608.18879 (v1), https://arxiv.org/abs/2608.18879.
Original paper copyright (c) 2026 Jahangir Cheshmavar, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_18879/README.md.
-/

public import Papers.arxiv_2608_18879.MultiLevel

/-!
# Truncated AR-Frame Operators and Multilevel Convergence

Truncated frame operators `S^{(N)}`, truncated subspaces `H^{(N)}`, strong operator convergence
`S^{(N)} x → S x`, stabilization and norm convergence of truncated dual vectors `(S^{(N)})⁻¹` to
`arDualFamily`, and norm convergence of truncated partial reconstructions `x_N → x`, inside
`namespace Papers.«arxiv-2608.18879»`.

## Main declarations

- **Truncated subspaces and operators**: `Papers.«arxiv-2608.18879».arTruncatedSubspace`,
  `Papers.«arxiv-2608.18879».arTruncatedFrameCLM`,
  `Papers.«arxiv-2608.18879».arTruncatedFrameCLM_nonneg`,
  `Papers.«arxiv-2608.18879».arTruncatedFrameCLM_le_succ`,
  `Papers.«arxiv-2608.18879».arTruncatedFrameCLM_le_arFrameCLM`,
  `Papers.«arxiv-2608.18879».tendsto_arTruncatedFrameCLM_apply`,
  `Papers.«arxiv-2608.18879».starProjection_arTruncatedSubspace_apply`,
  `Papers.«arxiv-2608.18879».arTruncatedFrameEquiv`.
- **Convergence of duals and reconstructions (eqs. (2)--(3))**:
  `Papers.«arxiv-2608.18879».arTruncatedDual_eq_arDualFamily_of_lt`,
  `Papers.«arxiv-2608.18879».tendsto_arTruncatedDual_eq_arDualFamily`,
  `Papers.«arxiv-2608.18879».hasSum_arTruncatedReconstruction_level`,
  `Papers.«arxiv-2608.18879».arTruncatedReconstruction`,
  `Papers.«arxiv-2608.18879».arTruncatedReconstruction_eq_sum_starProjection`,
  `Papers.«arxiv-2608.18879».tendsto_arTruncatedReconstruction`.

## Source correspondence

Corresponds to Section 1 (`\label{Sec1}`, lines 252--281) of `AR-Frames.tex`
(`arXiv:2608.18879v1`):
- Truncated operators `S^{(N)}`, monotonicity `0 ≤ S^{(N)} ≤ S^{(N+1)} ≤ S`, strong convergence,
  and invertibility on `H^{(N)}` (lines 252--265): `arTruncatedSubspace`, `arTruncatedFrameCLM`,
  `arTruncatedFrameEquiv`.
- Equations (2) and (3) (lines 266--281): `arTruncatedDual_eq_arDualFamily_of_lt`,
  `tendsto_arTruncatedDual_eq_arDualFamily`, `arTruncatedReconstruction`,
  `tendsto_arTruncatedReconstruction`.
-/

public noncomputable section

namespace Papers.arxiv_2608_18879

open Function Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

/-! ### 1. Truncated Subspaces and Projections -/

section TruncatedSubspaces

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {f : ι → H} {I_part : ℕ → Set ι}

variable (𝕜) in
/-- Truncated `N`-level subspace `H^{(N)} := closure (span {f i | i ∈ ⋃ k < N, I_part k})`. -/
def arTruncatedSubspace (f : ι → H) (I_part : ℕ → Set ι) (N : ℕ) : Submodule 𝕜 H :=
  (Submodule.span 𝕜 (f '' (⋃ k ∈ Finset.range N, I_part k))).topologicalClosure

variable (𝕜) in
/-- Definitional equation for `arTruncatedSubspace`. -/
theorem arTruncatedSubspace_def (f : ι → H) (I_part : ℕ → Set ι) (N : ℕ) :
    arTruncatedSubspace 𝕜 f I_part N =
      (Submodule.span 𝕜 (f '' (⋃ k ∈ Finset.range N, I_part k))).topologicalClosure := by
  rfl

/-- `arTruncatedSubspace 𝕜 f I_part N` is closed in `H`. -/
theorem isClosed_arTruncatedSubspace (f : ι → H) (I_part : ℕ → Set ι) (N : ℕ) :
    IsClosed (arTruncatedSubspace 𝕜 f I_part N : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Every `f i` with `i ∈ I_part k` and `k < N` belongs to `arTruncatedSubspace 𝕜 f I_part N`. -/
theorem mem_arTruncatedSubspace_of_lt {k N : ℕ} {i : ι} (hk : k < N) (hi : i ∈ I_part k) :
    f i ∈ arTruncatedSubspace 𝕜 f I_part N :=
  Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨i, Set.mem_biUnion (Finset.mem_range.mpr hk) hi, rfl⟩)

private lemma arLevelSubspace_le_arTruncatedSubspace {k N : ℕ} (hk : k < N) :
    arLevelSubspace 𝕜 f I_part k ≤ arTruncatedSubspace 𝕜 f I_part N := by
  rw [arLevelSubspace_def, arTruncatedSubspace_def]
  exact Submodule.topologicalClosure_mono
    (Submodule.span_mono (Set.image_mono (Set.subset_biUnion_of_mem (Finset.mem_range.mpr hk))))

private lemma arTruncatedSubspace_le_orthogonal_of_le (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {N j : ℕ} (hj : N ≤ j) :
    arTruncatedSubspace 𝕜 f I_part N ≤ (arLevelSubspace 𝕜 f I_part j)ᗮ := by
  rw [arTruncatedSubspace_def]
  refine Submodule.topologicalClosure_minimal _ ?_
    (arLevelSubspace 𝕜 f I_part j).isClosed_orthogonal
  rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
  obtain ⟨k, hk, hik⟩ := Set.mem_iUnion₂.mp hi
  exact Submodule.isOrtho_iff_le.mp ((isOrthogonalLevelDecomp_iff.mp hO)
    (Nat.ne_of_lt ((Finset.mem_range.mp hk).trans_le hj))) (mem_arLevelSubspace_of_mem hik)

end TruncatedSubspaces

/-! ### 2. Truncated Frame Operators and Convergence -/

section TruncatedOperators

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {f : ι → H} {w : ι → ℝ} {I_part : ℕ → Set ι} {A B : ℝ}

/-- Every truncated subspace `arTruncatedSubspace 𝕜 f I_part N` of a complete Hilbert space is
complete. -/
instance instCompleteSpaceArTruncatedSubspace (f : ι → H) (I_part : ℕ → Set ι) (N : ℕ) :
    CompleteSpace ↥(arTruncatedSubspace 𝕜 f I_part N) :=
  (isClosed_arTruncatedSubspace f I_part N).completeSpace_coe

/-- Truncated frame operator `S^{(N)} := ∑ k ∈ range N, S_k : H →L[𝕜] H`. -/
def arTruncatedFrameCLM (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι) (N : ℕ) : H →L[𝕜] H :=
  ∑ k ∈ Finset.range N, arLevelAmbientCLM hf I_part k

/-- Definitional equation for `arTruncatedFrameCLM`. -/
theorem arTruncatedFrameCLM_def (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι) (N : ℕ) :
    arTruncatedFrameCLM hf I_part N = ∑ k ∈ Finset.range N, arLevelAmbientCLM hf I_part k := by
  rfl

@[simp, grind =] theorem arTruncatedFrameCLM_zero (hf : IsWeightedBessel 𝕜 f w)
    (I_part : ℕ → Set ι) : arTruncatedFrameCLM hf I_part 0 = 0 := by
  simp [arTruncatedFrameCLM_def]

@[simp, grind =] theorem arTruncatedFrameCLM_succ (hf : IsWeightedBessel 𝕜 f w)
    (I_part : ℕ → Set ι) (N : ℕ) : arTruncatedFrameCLM hf I_part (N + 1) =
      arTruncatedFrameCLM hf I_part N + arLevelAmbientCLM hf I_part N := by
  rw [arTruncatedFrameCLM_def, Finset.sum_range_succ, arTruncatedFrameCLM_def]

/-- Every truncated frame operator `S^{(N)}` is nonnegative (`0 ≤ S^{(N)}`). -/
theorem arTruncatedFrameCLM_nonneg (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι) (N : ℕ) :
    0 ≤ arTruncatedFrameCLM hf I_part N :=
  Finset.sum_nonneg fun k _ ↦ by
    rw [arLevelAmbientCLM_def]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (isPositive_arFrameCLM (arLevelBessel hf I_part k))

/-- Monotonicity step `S^{(N)} ≤ S^{(N + 1)}` of the truncated frame operators. -/
theorem arTruncatedFrameCLM_le_succ (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι) (N : ℕ) :
    arTruncatedFrameCLM hf I_part N ≤ arTruncatedFrameCLM hf I_part (N + 1) := by
  rw [arTruncatedFrameCLM_succ, arLevelAmbientCLM_def]
  exact le_add_of_nonneg_right
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (isPositive_arFrameCLM (arLevelBessel hf I_part N)))

/-- Every truncated frame operator satisfies `S^{(N)} ≤ S` across an index partition `I_part`. -/
theorem arTruncatedFrameCLM_le_arFrameCLM (hf : IsWeightedBessel 𝕜 f w)
    (hI : IsIndexPartition I_part) (N : ℕ) : arTruncatedFrameCLM hf I_part N ≤ arFrameCLM hf := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(isSelfAdjoint_arFrameCLM hf).sub (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (arTruncatedFrameCLM_nonneg hf I_part N)).isSelfAdjoint, fun x ↦ ?_⟩
  have hsum : HasSum (fun k : ℕ ↦ RCLike.re ⟪arLevelAmbientCLM hf I_part k x, x⟫_𝕜)
      (RCLike.re ⟪arFrameCLM hf x, x⟫_𝕜) := by
    simpa [inner_re_symm] using RCLike.reCLM.hasSum
      ((innerSL 𝕜 x).hasSum (hasSum_arLevelAmbientCLM_eq_arFrameCLM hf hI x))
  have hle : ∑ k ∈ Finset.range N, RCLike.re ⟪arLevelAmbientCLM hf I_part k x, x⟫_𝕜 ≤
      RCLike.re ⟪arFrameCLM hf x, x⟫_𝕜 :=
    hsum.tsum_eq ▸ hsum.summable.sum_le_tsum (Finset.range N) fun k _ ↦ by
      rw [arLevelAmbientCLM_def]
      exact (ContinuousLinearMap.isPositive_def'.mp
        (isPositive_arFrameCLM (arLevelBessel hf I_part k))).2 x
  change 0 ≤ RCLike.re ⟪arFrameCLM hf x - arTruncatedFrameCLM hf I_part N x, x⟫_𝕜
  rw [arTruncatedFrameCLM_def, sum_apply, inner_sub_left, map_sub, sum_inner, map_sum, sub_nonneg]
  exact hle

/-- Strong-operator-topology convergence `S^{(N)} x → S x` as `N → ∞`. -/
theorem tendsto_arTruncatedFrameCLM_apply (hf : IsWeightedBessel 𝕜 f w)
    (hI : IsIndexPartition I_part) (x : H) :
    Tendsto (fun N : ℕ ↦ arTruncatedFrameCLM hf I_part N x) atTop (𝓝 (arFrameCLM hf x)) := by
  simpa [arTruncatedFrameCLM_def, sum_apply] using
    (hasSum_arLevelAmbientCLM_eq_arFrameCLM hf hI x).tendsto_sum_nat

/-- Under `IsOrthogonalLevelDecomp`, the orthogonal projection onto
`arTruncatedSubspace 𝕜 f I_part N` equals `∑ k ∈ range N, P_k x`. -/
theorem starProjection_arTruncatedSubspace_apply (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    (N : ℕ) (x : H) : (arTruncatedSubspace 𝕜 f I_part N).starProjection x =
      ∑ k ∈ Finset.range N, (arLevelSubspace 𝕜 f I_part k).starProjection x := by
  set u := ∑ k ∈ Finset.range N, (arLevelSubspace 𝕜 f I_part k).starProjection x
  have hu : u ∈ arTruncatedSubspace 𝕜 f I_part N :=
    Submodule.sum_mem _ fun k hk ↦ arLevelSubspace_le_arTruncatedSubspace
      (Finset.mem_range.mp hk) ((arLevelSubspace 𝕜 f I_part k).starProjection_apply_mem x)
  refine Submodule.eq_starProjection_of_mem_orthogonal hu ?_
  have hspan : Submodule.span 𝕜 (f '' (⋃ k ∈ Finset.range N, I_part k)) ≤
      (Submodule.span 𝕜 {x - u})ᗮ := by
    rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩ y hy
    obtain ⟨k, hk, hik⟩ := Set.mem_iUnion₂.mp hi
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hu_inner : ⟪f i, u⟫_𝕜 = ⟪f i, x⟫_𝕜 := by
      rw [inner_sum, Finset.sum_eq_single k]
      · have hsub := (Submodule.mem_orthogonal _ _).mp
          (Submodule.sub_starProjection_mem_orthogonal
            (K := arLevelSubspace 𝕜 f I_part k) x) (f i) (mem_arLevelSubspace_of_mem hik)
        rwa [inner_sub_right, sub_eq_zero, eq_comm] at hsub
      · intro j _ hjk
        exact ((isOrthogonalLevelDecomp_iff.mp hO) hjk.symm).inner_eq
          (mem_arLevelSubspace_of_mem hik)
          ((arLevelSubspace 𝕜 f I_part j).starProjection_apply_mem x)
      · intro hk'; exact (hk' hk).elim
    rw [inner_smul_left, inner_eq_zero_symm.mp (by rw [inner_sub_right, hu_inner, sub_self]),
      mul_zero]
  rw [arTruncatedSubspace_def]
  have hclos := Submodule.topologicalClosure_minimal _ hspan
    (Submodule.span 𝕜 {x - u}).isClosed_orthogonal
  exact (Submodule.mem_orthogonal _ _).mpr fun v hv ↦
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (hclos hv) (x - u)
      (Submodule.mem_span_singleton_self _))

/-- Every `arTruncatedFrameCLM hf I_part N x` belongs to `arTruncatedSubspace 𝕜 f I_part N`. -/
theorem arTruncatedFrameCLM_mem_arTruncatedSubspace (hf : IsWeightedBessel 𝕜 f w)
    (I_part : ℕ → Set ι) (N : ℕ) (x : H) :
    arTruncatedFrameCLM hf I_part N x ∈ arTruncatedSubspace 𝕜 f I_part N := by
  rw [arTruncatedFrameCLM_def, sum_apply]
  exact Submodule.sum_mem _ fun k hk ↦ arLevelSubspace_le_arTruncatedSubspace
    (Finset.mem_range.mp hk) (arLevelAmbientCLM_mem_arLevelSubspace hf I_part k x)

/-- On `arTruncatedSubspace 𝕜 f I_part N`, `arTruncatedFrameCLM` coincides with `arFrameCLM`. -/
theorem arTruncatedFrameCLM_eq_arFrameCLM_of_mem (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) {N : ℕ} {x : H}
    (hx : x ∈ arTruncatedSubspace 𝕜 f I_part N) :
    arTruncatedFrameCLM hf.isWeightedBessel I_part N x = arFrameCLM hf.isWeightedBessel x := by
  have hsum := hasSum_arLevelAmbientCLM_eq_arFrameCLM hf.isWeightedBessel hf.isIndexPartition x
  have hfin : HasSum (fun k : ℕ ↦ arLevelAmbientCLM hf.isWeightedBessel I_part k x)
      (∑ k ∈ Finset.range N, arLevelAmbientCLM hf.isWeightedBessel I_part k x) :=
    hasSum_sum_of_ne_finset_zero fun j hj ↦
      arLevelAmbientCLM_eq_zero_of_mem_orthogonal hf.isWeightedBessel I_part j
        (arTruncatedSubspace_le_orthogonal_of_le hO
          (Nat.le_of_not_lt (Finset.mem_range.not.mp hj)) hx)
  rw [arTruncatedFrameCLM_def, sum_apply]; exact hfin.unique hsum

private def arTruncatedRestrictionCLM (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι)
    (N : ℕ) : ↥(arTruncatedSubspace 𝕜 f I_part N) →L[𝕜] ↥(arTruncatedSubspace 𝕜 f I_part N) :=
  (arTruncatedFrameCLM hf I_part N).restrict
    (fun x _ ↦ arTruncatedFrameCLM_mem_arTruncatedSubspace hf I_part N x)

/-- Topological linear isomorphism `(S^{(N)})|_{H^{(N)}} : ↥H^{(N)} ≃L[𝕜] ↥H^{(N)}`. -/
def arTruncatedFrameEquiv (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (N : ℕ) :
    ↥(arTruncatedSubspace 𝕜 f I_part N) ≃L[𝕜] ↥(arTruncatedSubspace 𝕜 f I_part N) :=
  coerciveSelfAdjointEquiv (arTruncatedRestrictionCLM hf.isWeightedBessel I_part N) hf.lower_pos
    fun u ↦ by
      change A * ‖u‖ ^ 2 ≤ RCLike.re ⟪arTruncatedFrameCLM hf.isWeightedBessel I_part N (u : H),
        (u : H)⟫_𝕜
      rw [arTruncatedFrameCLM_eq_arFrameCLM_of_mem hf hO u.2, re_inner_arFrameCLM_self,
        norm_arAnalysisCLM_apply_sq]
      exact hf.lower_le_tsum (u : H)

private lemma coe_arTruncatedFrameEquiv (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (N : ℕ) :
    (arTruncatedFrameEquiv hf hO N :
      ↥(arTruncatedSubspace 𝕜 f I_part N) →L[𝕜] ↥(arTruncatedSubspace 𝕜 f I_part N)) =
      arTruncatedRestrictionCLM hf.isWeightedBessel I_part N :=
  coe_coerciveSelfAdjointEquiv _ _ _

/-- Definitional equation for `arTruncatedFrameEquiv` coerced to `H`. -/
theorem arTruncatedFrameEquiv_def (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (N : ℕ) (u : ↥(arTruncatedSubspace 𝕜 f I_part N)) :
    (arTruncatedFrameEquiv hf hO N u : H) =
      arTruncatedFrameCLM hf.isWeightedBessel I_part N (u : H) :=
  congrArg Subtype.val (DFunLike.congr_fun (coe_arTruncatedFrameEquiv hf hO N) u)

@[simp, grind =] theorem coe_arTruncatedFrameEquiv_apply
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (N : ℕ)
    (u : ↥(arTruncatedSubspace 𝕜 f I_part N)) : (arTruncatedFrameEquiv hf hO N u : H) =
      arTruncatedFrameCLM hf.isWeightedBessel I_part N (u : H) :=
  arTruncatedFrameEquiv_def hf hO N u

/-- On `arTruncatedSubspace 𝕜 f I_part N`, `(S^{(N)})⁻¹` agrees with `S⁻¹`. -/
theorem coe_arTruncatedFrameEquiv_symm_apply (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (N : ℕ) (u : ↥(arTruncatedSubspace 𝕜 f I_part N)) :
    ((arTruncatedFrameEquiv hf hO N).symm u : H) = (arFrameEquiv hf).symm (u : H) := by
  refine ((arFrameEquiv hf).symm_apply_eq.mpr ?_).symm
  let v := (arTruncatedFrameEquiv hf hO N).symm u
  have hv : arTruncatedFrameEquiv hf hO N v = u :=
    (arTruncatedFrameEquiv hf hO N).apply_symm_apply u
  calc (u : H) = (arTruncatedFrameEquiv hf hO N v : H) := congrArg Subtype.val hv.symm
    _ = arTruncatedFrameCLM hf.isWeightedBessel I_part N (v : H) :=
        coe_arTruncatedFrameEquiv_apply hf hO N v
    _ = arFrameCLM hf.isWeightedBessel (v : H) :=
        arTruncatedFrameCLM_eq_arFrameCLM_of_mem hf hO v.2
    _ = arFrameEquiv hf (v : H) := (arFrameEquiv_apply hf _).symm

/-- Exact finite-level stabilization `(S^{(N)})⁻¹ ((w i : 𝕜) • f i) = arDualFamily hf i` for
`i ∈ I_part k` and `k < N`. -/
theorem arTruncatedDual_eq_arDualFamily_of_lt (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) {k N : ℕ} {i : ι} (hk : k < N) (hi : i ∈ I_part k) :
    (((arTruncatedFrameEquiv hf hO N).symm
      ⟨(w i : 𝕜) • f i, Submodule.smul_mem _ _ (mem_arTruncatedSubspace_of_lt hk hi)⟩) : H) =
      arDualFamily hf i :=
  (coe_arTruncatedFrameEquiv_symm_apply hf hO N _).trans (arDualFamily_def hf i).symm

/-- Norm convergence `lim_{N → ∞} (S^{(N)})⁻¹ (P^{(N)} (w_i f_i)) = arDualFamily hf i`. -/
theorem tendsto_arTruncatedDual_eq_arDualFamily (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (i : ι) :
    Tendsto (fun N : ℕ ↦
      (((arTruncatedFrameEquiv hf hO N).symm
        ((arTruncatedSubspace 𝕜 f I_part N).orthogonalProjectionOnto ((w i : 𝕜) • f i))) : H))
      atTop (𝓝 (arDualFamily hf i)) := by
  obtain ⟨k, hi, -⟩ := hf.isIndexPartition.existsUnique_mem i
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩)
  have hfi : f i ∈ arTruncatedSubspace 𝕜 f I_part N :=
    mem_arTruncatedSubspace_of_lt (Nat.lt_of_succ_le hN) hi
  have hproj : (arTruncatedSubspace 𝕜 f I_part N).orthogonalProjectionOnto ((w i : 𝕜) • f i) =
      ⟨(w i : 𝕜) • f i, Submodule.smul_mem _ _ hfi⟩ := by
    ext; simp [Submodule.starProjection_eq_self_iff.mpr hfi]
  dsimp only; rw [hproj, arTruncatedDual_eq_arDualFamily_of_lt hf hO (Nat.lt_of_succ_le hN) hi]

/-- Unconditional `HasSum` convergence of the `k`-th level (`k < N`) truncated reconstruction
series to `P_k x`. -/
theorem hasSum_arTruncatedReconstruction_level (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) {k N : ℕ} (hk : k < N) (x : H) :
    HasSum (fun i : ↥(I_part k) ↦ (w i : 𝕜) • ⟪f i, x⟫_𝕜 •
      (((arTruncatedFrameEquiv hf hO N).symm
        ⟨f i, mem_arTruncatedSubspace_of_lt hk i.2⟩) : H))
      ((arLevelSubspace 𝕜 f I_part k).starProjection x) := by
  have hmap := (hasSum_arLevelAmbientCLM hf.isWeightedBessel I_part k x).map
    ((arFrameEquiv hf).symm : H →L[𝕜] H).toLinearMap (arFrameEquiv hf).symm.continuous
  have hPk : arLevelAmbientCLM hf.isWeightedBessel I_part k x =
      arFrameEquiv hf ((arLevelSubspace 𝕜 f I_part k).starProjection x) := by
    calc arLevelAmbientCLM hf.isWeightedBessel I_part k x
        = arLevelAmbientCLM hf.isWeightedBessel I_part k
            ((arLevelSubspace 𝕜 f I_part k).starProjection x) := by
          simpa using DFunLike.congr_fun
            (arLevelAmbientCLM_comp_starProjection hf.isWeightedBessel I_part k).symm x
      _ = arFrameCLM hf.isWeightedBessel ((arLevelSubspace 𝕜 f I_part k).starProjection x) :=
          (arFrameCLM_apply_of_mem_arLevelSubspace hf hO
            ((arLevelSubspace 𝕜 f I_part k).starProjection_apply_mem x)).symm
      _ = arFrameEquiv hf ((arLevelSubspace 𝕜 f I_part k).starProjection x) :=
          (arFrameEquiv_apply hf _).symm
  have htarget : ((arFrameEquiv hf).symm : H →L[𝕜] H)
      (arLevelAmbientCLM hf.isWeightedBessel I_part k x) =
      (arLevelSubspace 𝕜 f I_part k).starProjection x := by
    rw [hPk, ContinuousLinearEquiv.coe_coe, (arFrameEquiv hf).symm_apply_apply]
  rw [ContinuousLinearMap.coe_coe, htarget] at hmap
  refine hmap.congr_fun fun i ↦ ?_
  dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe]
  rw [map_smul, map_smul, coe_arTruncatedFrameEquiv_symm_apply]

/-- Truncated `N`-level signal reconstruction
`x_N := ∑ k < N, ∑' i : I_part k, (w i : 𝕜) • ⟪f i, x⟫_𝕜 • (S^{(N)})⁻¹ (f i)`. -/
def arTruncatedReconstruction (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (N : ℕ) (x : H) : H :=
  ∑ k ∈ (Finset.range N).attach, ∑' i : ↥(I_part k.1), (w i : 𝕜) • ⟪f i, x⟫_𝕜 •
    (((arTruncatedFrameEquiv hf hO N).symm
      ⟨f i, mem_arTruncatedSubspace_of_lt (Finset.mem_range.mp k.2) i.2⟩) : H)

/-- Definitional equation for `arTruncatedReconstruction`. -/
theorem arTruncatedReconstruction_def (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (N : ℕ) (x : H) :
    arTruncatedReconstruction hf hO N x =
      ∑ k ∈ (Finset.range N).attach, ∑' i : ↥(I_part k.1), (w i : 𝕜) • ⟪f i, x⟫_𝕜 •
        (((arTruncatedFrameEquiv hf hO N).symm
          ⟨f i, mem_arTruncatedSubspace_of_lt (Finset.mem_range.mp k.2) i.2⟩) : H) := by
  rfl

@[simp, grind =] theorem arTruncatedReconstruction_eq_sum_starProjection
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    (N : ℕ) (x : H) : arTruncatedReconstruction hf hO N x =
      ∑ k ∈ Finset.range N, (arLevelSubspace 𝕜 f I_part k).starProjection x := by
  rw [arTruncatedReconstruction_def, ← Finset.sum_attach (Finset.range N)
    (fun k ↦ (arLevelSubspace 𝕜 f I_part k).starProjection x)]
  exact Finset.sum_congr rfl fun k _ ↦
    (hasSum_arTruncatedReconstruction_level hf hO (Finset.mem_range.mp k.2) x).tsum_eq

/-- Norm convergence `arTruncatedReconstruction hf hO N x → x` as `N → ∞` for every `x : H`. -/
theorem tendsto_arTruncatedReconstruction (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (x : H) :
    Tendsto (fun N : ℕ ↦ arTruncatedReconstruction hf hO N x) atTop (𝓝 x) := by
  simp_rw [arTruncatedReconstruction_eq_sum_starProjection, ← coe_arHilbertSumEquiv_apply hf hO x]
  exact (hasSum_coe_arHilbertSumEquiv hf hO x).tendsto_sum_nat

end TruncatedOperators

end Papers.arxiv_2608_18879
