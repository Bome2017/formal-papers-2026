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

public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
public import Papers.arxiv_2608_18879.Operators

/-!
# Orthogonal Multi-Resolution Decompositions and Levelwise Frame Operators

Orthogonal level subspaces, Hilbert direct-sum unitary equivalence `arHilbertSumEquiv`,
levelwise frame operators `S_k`, and block-diagonalization of `S` and `S⁻¹`, inside
`namespace Papers.«arxiv-2608.18879»`.

## Main declarations

- **Orthogonal level subspaces**: `Papers.«arxiv-2608.18879».arLevelSubspace`,
  `Papers.«arxiv-2608.18879».IsOrthogonalLevelDecomp`,
  `Papers.«arxiv-2608.18879».isOrthogonalLevelDecomp_iff_inner_eq_zero`,
  `Papers.«arxiv-2608.18879».IsOrthogonalLevelDecomp.orthogonalFamily`,
  `Papers.«arxiv-2608.18879».IsARFrameWithBounds.iSup_arLevelSubspace_orthogonal_eq_bot`,
  `Papers.«arxiv-2608.18879».arLevelBessel`,
  `Papers.«arxiv-2608.18879».isARFrameWithBounds_levelSubspace`.
- **Hilbert direct sum and level frame operators**:
  `Papers.«arxiv-2608.18879».arHilbertSumEquiv`,
  `Papers.«arxiv-2608.18879».arLevelAmbientCLM`,
  `Papers.«arxiv-2608.18879».arLevelFrameCLM`,
  `Papers.«arxiv-2608.18879».arLevelFrameEquiv`,
  `Papers.«arxiv-2608.18879».smul_one_le_arLevelFrameCLM`,
  `Papers.«arxiv-2608.18879».arLevelFrameCLM_le_smul_one`,
  `Papers.«arxiv-2608.18879».conj_arHilbertSumEquiv_arFrameCLM`,
  `Papers.«arxiv-2608.18879».conj_arHilbertSumEquiv_arFrameEquiv_symm`.

## Source correspondence

Corresponds to Section 1 (`\label{Sec1}`, lines 233--252) of `AR-Frames.tex`
(`arXiv:2608.18879v1`):
- Orthogonal decomposition `H = ⊕_k H_k` and levelwise frames (lines 234--241):
  `arLevelSubspace` through `isARFrameWithBounds_levelSubspace`, `arHilbertSumEquiv`.
- Levelwise and full `AR`-frame operators `S_k`, `S = ∑_k S_k` (lines 242--252):
  `arLevelAmbientCLM`, `hasSum_arLevelAmbientCLM_eq_arFrameCLM`, `arLevelFrameCLM`,
  `arLevelFrameEquiv`, `conj_arHilbertSumEquiv_arFrameCLM`,
  `conj_arHilbertSumEquiv_arFrameEquiv_symm`.
-/

public noncomputable section

namespace Papers.arxiv_2608_18879

open Function Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

/-! ### 1. Resolution Subspaces and Orthogonal Level Decompositions -/

section LevelSubspaces

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {f : ι → H} {w : ι → ℝ} {I_part : ℕ → Set ι} {A B : ℝ}

variable (𝕜) in
/-- Closed `k`-th resolution subspace `H_k := closure (span {f i | i ∈ I_part k})` of `H`. -/
def arLevelSubspace (f : ι → H) (I_part : ℕ → Set ι) (k : ℕ) : Submodule 𝕜 H :=
  (Submodule.span 𝕜 (f '' I_part k)).topologicalClosure

variable (𝕜) in
/-- Definitional equation for `arLevelSubspace`. -/
theorem arLevelSubspace_def (f : ι → H) (I_part : ℕ → Set ι) (k : ℕ) :
    arLevelSubspace 𝕜 f I_part k = (Submodule.span 𝕜 (f '' I_part k)).topologicalClosure := by
  rfl

/-- `arLevelSubspace 𝕜 f I_part k` is a closed subspace of `H`. -/
theorem isClosed_arLevelSubspace (f : ι → H) (I_part : ℕ → Set ι) (k : ℕ) :
    IsClosed (arLevelSubspace 𝕜 f I_part k : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Every vector `f i` with `i ∈ I_part k` belongs to `arLevelSubspace 𝕜 f I_part k`. -/
theorem mem_arLevelSubspace_of_mem {k : ℕ} {i : ι} (hi : i ∈ I_part k) :
    f i ∈ arLevelSubspace 𝕜 f I_part k :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- Vectors orthogonal to `arLevelSubspace 𝕜 f I_part k` are orthogonal to `f i`
(`i ∈ I_part k`). -/
theorem inner_eq_zero_of_mem_orthogonal_arLevelSubspace {k : ℕ} {x : H}
    (hx : x ∈ (arLevelSubspace 𝕜 f I_part k)ᗮ) {i : ι} (hi : i ∈ I_part k) : ⟪f i, x⟫_𝕜 = 0 :=
  (Submodule.mem_orthogonal _ _).mp hx (f i) (mem_arLevelSubspace_of_mem hi)

private lemma mem_orthogonal_arLevelSubspace_iff {k : ℕ} {x : H} :
    x ∈ (arLevelSubspace 𝕜 f I_part k)ᗮ ↔ ∀ i ∈ I_part k, ⟪f i, x⟫_𝕜 = 0 := by
  refine ⟨fun hx i hi ↦ inner_eq_zero_of_mem_orthogonal_arLevelSubspace hx hi, fun hx ↦ ?_⟩
  have hspan : Submodule.span 𝕜 (f '' I_part k) ≤ (Submodule.span 𝕜 {x})ᗮ := by
    rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩ y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_smul_left, inner_eq_zero_symm.mp (hx i hi), mul_zero]
  have hclos := Submodule.topologicalClosure_minimal _ hspan
    (Submodule.span 𝕜 {x}).isClosed_orthogonal
  exact (Submodule.mem_orthogonal _ _).mpr fun u hu ↦
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (hclos hu) x
      (Submodule.mem_span_singleton_self x))

variable (𝕜) in
/-- Pairwise orthogonality of the resolution subspaces `arLevelSubspace 𝕜 f I_part k`. -/
def IsOrthogonalLevelDecomp (f : ι → H) (I_part : ℕ → Set ι) : Prop :=
  Pairwise fun k j ↦ (arLevelSubspace 𝕜 f I_part k).IsOrtho (arLevelSubspace 𝕜 f I_part j)

variable (𝕜) in
/-- Definitional equation for `IsOrthogonalLevelDecomp`. -/
theorem isOrthogonalLevelDecomp_def (f : ι → H) (I_part : ℕ → Set ι) :
    IsOrthogonalLevelDecomp 𝕜 f I_part =
      Pairwise fun k j ↦ (arLevelSubspace 𝕜 f I_part k).IsOrtho (arLevelSubspace 𝕜 f I_part j) := by
  rfl

@[simp, grind =] theorem isOrthogonalLevelDecomp_iff :
    IsOrthogonalLevelDecomp 𝕜 f I_part ↔
      Pairwise fun k j ↦ (arLevelSubspace 𝕜 f I_part k).IsOrtho (arLevelSubspace 𝕜 f I_part j) := by
  rfl

/-- Pairwise orthogonality of level subspaces holds iff generators from distinct levels are
orthogonal. -/
theorem isOrthogonalLevelDecomp_iff_inner_eq_zero :
    IsOrthogonalLevelDecomp 𝕜 f I_part ↔
      ∀ k j, k ≠ j → ∀ i ∈ I_part k, ∀ i' ∈ I_part j, ⟪f i, f i'⟫_𝕜 = 0 := by
  refine ⟨fun hO k j hkj i hi i' hi' ↦
    (hO hkj).inner_eq (mem_arLevelSubspace_of_mem hi) (mem_arLevelSubspace_of_mem hi'),
    fun h k j hkj ↦ Submodule.isOrtho_iff_le.mpr ?_⟩
  refine Submodule.topologicalClosure_minimal _ ?_
    (arLevelSubspace 𝕜 f I_part j).isClosed_orthogonal
  rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
  exact mem_orthogonal_arLevelSubspace_iff.mpr fun i' hi' ↦ h j k hkj.symm i' hi' i hi

/-- Bundled `OrthogonalFamily` of resolution subspaces from `IsOrthogonalLevelDecomp`. -/
theorem IsOrthogonalLevelDecomp.orthogonalFamily (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) :
    OrthogonalFamily 𝕜 (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k))
      (fun k ↦ (arLevelSubspace 𝕜 f I_part k).subtypeₗᵢ) :=
  fun _ _ hkj u v ↦ (hO hkj).inner_eq u.2 v.2

/-- For an `AR`-frame, the supremum of all resolution subspaces has trivial orthogonal
complement. -/
theorem IsARFrameWithBounds.iSup_arLevelSubspace_orthogonal_eq_bot
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    (⨆ k : ℕ, arLevelSubspace 𝕜 f I_part k)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; refine hf.eq_zero_of_forall_inner_eq_zero fun i ↦ ?_
  obtain ⟨k, hk, -⟩ := hf.isIndexPartition.existsUnique_mem i
  exact inner_eq_zero_of_mem_orthogonal_arLevelSubspace
    (Submodule.orthogonal_le (le_iSup (arLevelSubspace 𝕜 f I_part) k) hx) hk

private lemma isWeightedBesselWithBound_level (hB : IsWeightedBesselWithBound 𝕜 f w B)
    (I_part : ℕ → Set ι) (k : ℕ) :
    IsWeightedBesselWithBound 𝕜 (fun i : ↥(I_part k) ↦ f i) (fun i : ↥(I_part k) ↦ w i) B := by
  refine isWeightedBesselWithBound_iff.mpr ⟨fun i ↦ hB.pos_weight i.1, hB.nonneg, fun x ↦ ?_⟩
  have hs : Summable (fun i : ↥(I_part k) ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) :=
    (hB.summable x).comp_injective Subtype.val_injective
  have hle : (∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ≤ ∑' i : ι, w i * ‖⟪f i, x⟫_𝕜‖ ^ 2 :=
    hs.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun i _ ↦ mul_nonneg (hB.pos_weight i).le (sq_nonneg _)) (fun _ ↦ le_rfl) (hB.summable x)
  exact ⟨hs, hle.trans (hB.tsum_le x)⟩

/-- Restriction of a weighted Bessel family `(f, w)` to level `I_part k` remains weighted Bessel. -/
theorem arLevelBessel (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι) (k : ℕ) :
    IsWeightedBessel 𝕜 (fun i : ↥(I_part k) ↦ f i) (fun i : ↥(I_part k) ↦ w i) := by
  obtain ⟨B, hB⟩ := isWeightedBessel_iff.mp hf
  exact isWeightedBessel_iff.mpr ⟨B, isWeightedBesselWithBound_level hB I_part k⟩

/-- On `arLevelSubspace 𝕜 f I_part k` under `IsOrthogonalLevelDecomp`, the level energy equals the
full `AR`-frame energy. -/
theorem level_tsum_eq_total_of_mem (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) {k : ℕ} {x : H}
    (hx : x ∈ arLevelSubspace 𝕜 f I_part k) :
    (∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) = ∑' i : ι, w i * ‖⟪f i, x⟫_𝕜‖ ^ 2 := by
  rw [← hf.iterated_tsum_eq_tsum x, tsum_eq_single k fun j hjk ↦ ?_]
  have h0 : (fun i : ↥(I_part j) ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) = 0 := by
    ext i; simp [(hO hjk).inner_eq (mem_arLevelSubspace_of_mem i.2) hx]
  rw [h0]; exact tsum_zero

/-- Under `IsOrthogonalLevelDecomp`, each level family `{f i}_{i ∈ I_part k}` is a weighted
`(A, B)`-`AR`-frame on `↥(arLevelSubspace 𝕜 f I_part k)`. -/
theorem isARFrameWithBounds_levelSubspace (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (k : ℕ) :
    IsARFrameWithBounds 𝕜
      (fun i : ↥(I_part k) ↦ (⟨f i, mem_arLevelSubspace_of_mem i.2⟩ :
        ↥(arLevelSubspace 𝕜 f I_part k)))
      (fun i : ↥(I_part k) ↦ w i) (singleLevelPartition ↥(I_part k)) A B := by
  refine isARFrameWithBounds_iff.mpr ⟨fun i ↦ hf.pos_weight i.1,
    isIndexPartition_singleLevelPartition _, hf.lower_pos, hf.upper_pos, fun u ↦ ?_⟩
  have hsum : Summable (fun i : ↥(I_part k) ↦ w i * ‖⟪f i, (u : H)⟫_𝕜‖ ^ 2) :=
    ((isARFrameWithBounds_iff.mp hf).2.2.2.2 (u : H)).1 k
  have hiter := ((isIndexPartition_singleLevelPartition ↥(I_part k)).summable_iff_iterated
    (fun i : ↥(I_part k) ↦ mul_nonneg (hf.pos_weight i.1).le (sq_nonneg _))).mp hsum
  have htsum := (isIndexPartition_singleLevelPartition ↥(I_part k)).tsum_eq_iterated hsum
  have htot := level_tsum_eq_total_of_mem hf hO u.2
  have heq : (∑' k_1 : ℕ, ∑' i : ↥(singleLevelPartition ↥(I_part k) k_1),
      w i.1.1 * ‖⟪(⟨f i.1.1, mem_arLevelSubspace_of_mem i.1.2⟩ :
        ↥(arLevelSubspace 𝕜 f I_part k)), u⟫_𝕜‖ ^ 2) =
      ∑' k_1 : ℕ, ∑' i : ↥(singleLevelPartition ↥(I_part k) k_1),
        w i.1.1 * ‖⟪f i.1.1, (u : H)⟫_𝕜‖ ^ 2 := rfl
  refine ⟨hiter.1, hiter.2, ?_, ?_⟩ <;> rw [heq, htsum, htot]
  · exact hf.lower_le_tsum (u : H)
  · exact hf.tsum_le_upper (u : H)

end LevelSubspaces

/-! ### 2. Hilbert Direct Sum and Levelwise Frame Operators -/

section HilbertSumAndLevelOperators

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {f : ι → H} {w : ι → ℝ} {I_part : ℕ → Set ι} {A B : ℝ}

/-- Every resolution subspace `arLevelSubspace 𝕜 f I_part k` of a complete Hilbert space is
complete. -/
instance instCompleteSpaceArLevelSubspace (f : ι → H) (I_part : ℕ → Set ι) (k : ℕ) :
    CompleteSpace ↥(arLevelSubspace 𝕜 f I_part k) :=
  (isClosed_arLevelSubspace f I_part k).completeSpace_coe

/-- Unitary equivalence `H ≃ₗᵢ[𝕜] ℓ²(ℕ, fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k))`. -/
def arHilbertSumEquiv (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) :
    H ≃ₗᵢ[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 :=
  Submodule.hilbertSumEquiv (arLevelSubspace 𝕜 f I_part) hO.orthogonalFamily
    hf.iSup_arLevelSubspace_orthogonal_eq_bot

/-- Definitional equation for `arHilbertSumEquiv`. -/
theorem arHilbertSumEquiv_def (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) :
    arHilbertSumEquiv hf hO = Submodule.hilbertSumEquiv (arLevelSubspace 𝕜 f I_part)
      hO.orthogonalFamily hf.iSup_arLevelSubspace_orthogonal_eq_bot := by
  rfl

@[simp, grind =] theorem arHilbertSumEquiv_apply_coord (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (x : H) (k : ℕ) :
    arHilbertSumEquiv hf hO x k = (arLevelSubspace 𝕜 f I_part k).orthogonalProjectionOnto x :=
  Submodule.hilbertSumEquiv_apply_coord _ _ _ x k

/-- Coerced to `H`, the `k`-th coordinate of `arHilbertSumEquiv hf hO x` is `P_k x`. -/
theorem coe_arHilbertSumEquiv_apply (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (x : H) (k : ℕ) :
    ((arHilbertSumEquiv hf hO x) k : H) = (arLevelSubspace 𝕜 f I_part k).starProjection x :=
  Submodule.coe_hilbertSumEquiv_apply _ _ _ x k

@[simp, grind =] theorem arHilbertSumEquiv_symm_single (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (k : ℕ) (u : ↥(arLevelSubspace 𝕜 f I_part k)) :
    (arHilbertSumEquiv hf hO).symm (lp.single 2 k u) = (u : H) :=
  Submodule.hilbertSumEquiv_symm_single _ _ _ k u

/-- Inverse of `arHilbertSumEquiv`, summing level components unconditionally in `H`. -/
theorem arHilbertSumEquiv_symm_apply (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    (v : lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) :
    (arHilbertSumEquiv hf hO).symm v = ∑' k, (v k : H) :=
  Submodule.hilbertSumEquiv_symm_apply _ _ _ v

/-- Unconditional norm-convergent orthogonal expansion `∑' k, P_k x = x` in `H`. -/
theorem hasSum_coe_arHilbertSumEquiv (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (x : H) :
    HasSum (fun k ↦ ((arHilbertSumEquiv hf hO x) k : H)) x :=
  Submodule.hasSum_coe_hilbertSumEquiv _ _ _ x

/-- Ambient `k`-th level frame operator `H →L[𝕜] H` summing `(w i : 𝕜) • ⟪f i, x⟫_𝕜 • f i` over
`i : ↥(I_part k)`. -/
def arLevelAmbientCLM (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι) (k : ℕ) : H →L[𝕜] H :=
  arFrameCLM (arLevelBessel hf I_part k)

/-- Definitional equation for `arLevelAmbientCLM`. -/
theorem arLevelAmbientCLM_def (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι) (k : ℕ) :
    arLevelAmbientCLM hf I_part k = arFrameCLM (arLevelBessel hf I_part k) := by
  rfl

/-- Unconditional `HasSum` representation of `arLevelAmbientCLM hf I_part k x` in `H`. -/
theorem hasSum_arLevelAmbientCLM (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι) (k : ℕ)
    (x : H) : HasSum (fun i : ↥(I_part k) ↦ (w i : 𝕜) • ⟪f i, x⟫_𝕜 • f i)
      (arLevelAmbientCLM hf I_part k x) :=
  hasSum_arFrameCLM (arLevelBessel hf I_part k) x

/-- Every image vector `arLevelAmbientCLM hf I_part k x` lies in `arLevelSubspace 𝕜 f I_part k`. -/
theorem arLevelAmbientCLM_mem_arLevelSubspace (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι)
    (k : ℕ) (x : H) : arLevelAmbientCLM hf I_part k x ∈ arLevelSubspace 𝕜 f I_part k :=
  (isClosed_arLevelSubspace f I_part k).mem_of_tendsto (hasSum_arLevelAmbientCLM hf I_part k x)
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_arLevelSubspace_of_mem i.2)))

/-- `arLevelAmbientCLM hf I_part k x = 0` whenever `x ∈ (arLevelSubspace 𝕜 f I_part k)ᗮ`. -/
theorem arLevelAmbientCLM_eq_zero_of_mem_orthogonal (hf : IsWeightedBessel 𝕜 f w)
    (I_part : ℕ → Set ι) (k : ℕ) {x : H} (hx : x ∈ (arLevelSubspace 𝕜 f I_part k)ᗮ) :
    arLevelAmbientCLM hf I_part k x = 0 := by
  have h0 : (fun i : ↥(I_part k) ↦ (w i : 𝕜) • ⟪f i, x⟫_𝕜 • f i) = 0 := by
    ext i; simp [inner_eq_zero_of_mem_orthogonal_arLevelSubspace hx i.2]
  exact (h0 ▸ hasSum_arLevelAmbientCLM hf I_part k x).unique hasSum_zero

/-- Under `IsOrthogonalLevelDecomp`, `arLevelAmbientCLM` at level `k` annihilates `H_j`
(`j ≠ k`). -/
theorem arLevelAmbientCLM_eq_zero_of_mem_other (hf : IsWeightedBessel 𝕜 f w)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) {j k : ℕ} (hjk : j ≠ k) {x : H}
    (hx : x ∈ arLevelSubspace 𝕜 f I_part j) : arLevelAmbientCLM hf I_part k x = 0 :=
  arLevelAmbientCLM_eq_zero_of_mem_orthogonal hf I_part k (Submodule.isOrtho_iff_le.mp (hO hjk) hx)

/-- `arLevelAmbientCLM` factors on the right through
`(arLevelSubspace 𝕜 f I_part k).starProjection`. -/
theorem arLevelAmbientCLM_comp_starProjection (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι)
    (k : ℕ) : (arLevelAmbientCLM hf I_part k).comp (arLevelSubspace 𝕜 f I_part k).starProjection =
      arLevelAmbientCLM hf I_part k := by
  ext x
  have h0 := arLevelAmbientCLM_eq_zero_of_mem_orthogonal hf I_part k
    (Submodule.sub_starProjection_mem_orthogonal (K := arLevelSubspace 𝕜 f I_part k) x)
  rw [map_sub, sub_eq_zero] at h0; exact h0.symm

/-- Strong-operator-topology series `∑' k, arLevelAmbientCLM hf I_part k x = arFrameCLM hf x`. -/
theorem hasSum_arLevelAmbientCLM_eq_arFrameCLM (hf : IsWeightedBessel 𝕜 f w)
    (hI : IsIndexPartition I_part) (x : H) :
    HasSum (fun k : ℕ ↦ arLevelAmbientCLM hf I_part k x) (arFrameCLM hf x) := by
  have hsig : HasSum (fun p : Σ k : ℕ, ↥(I_part k) ↦
      (w p.2.1 : 𝕜) • ⟪f p.2.1, x⟫_𝕜 • f p.2.1) (arFrameCLM hf x) :=
    ((hI.sigmaEquiv.hasSum_iff).mpr (hasSum_arFrameCLM hf x)).congr_fun fun p ↦ by
      simp [hI.sigmaEquiv_apply]
  exact hsig.sigma fun k ↦ hasSum_arLevelAmbientCLM hf I_part k x

/-- Restricted `k`-th level frame operator `S_k : ↥H_k →L[𝕜] ↥H_k`. -/
def arLevelFrameCLM (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι) (k : ℕ) :
    ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k) :=
  (arLevelAmbientCLM hf I_part k).restrict
    (fun x _ ↦ arLevelAmbientCLM_mem_arLevelSubspace hf I_part k x)

/-- Definitional equation for `arLevelFrameCLM`. -/
theorem arLevelFrameCLM_def (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι) (k : ℕ) :
    arLevelFrameCLM hf I_part k = (arLevelAmbientCLM hf I_part k).restrict
      (fun x _ ↦ arLevelAmbientCLM_mem_arLevelSubspace hf I_part k x) := by
  rfl

@[simp, grind =] theorem coe_arLevelFrameCLM_apply (hf : IsWeightedBessel 𝕜 f w)
    (I_part : ℕ → Set ι) (k : ℕ) (u : ↥(arLevelSubspace 𝕜 f I_part k)) :
    (arLevelFrameCLM hf I_part k u : H) = arLevelAmbientCLM hf I_part k (u : H) := by
  rfl

/-- Unconditional `HasSum` expansion of `(arLevelFrameCLM hf I_part k u : H)` in `H`. -/
theorem hasSum_coe_arLevelFrameCLM (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι) (k : ℕ)
    (u : ↥(arLevelSubspace 𝕜 f I_part k)) :
    HasSum (fun i : ↥(I_part k) ↦ (w i : 𝕜) • ⟪f i, (u : H)⟫_𝕜 • f i)
      (arLevelFrameCLM hf I_part k u : H) :=
  coe_arLevelFrameCLM_apply hf I_part k u ▸ hasSum_arLevelAmbientCLM hf I_part k (u : H)

/-- Self-adjointness of `arLevelFrameCLM hf I_part k`. -/
theorem isSelfAdjoint_arLevelFrameCLM (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι) (k : ℕ) :
    IsSelfAdjoint (arLevelFrameCLM hf I_part k) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦
    (isSelfAdjoint_arFrameCLM (arLevelBessel hf I_part k)).isSymmetric (u : H) (v : H)

/-- Positivity of `arLevelFrameCLM hf I_part k`. -/
theorem isPositive_arLevelFrameCLM (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι) (k : ℕ) :
    ContinuousLinearMap.IsPositive (arLevelFrameCLM hf I_part k) :=
  ContinuousLinearMap.isPositive_def'.mpr ⟨isSelfAdjoint_arLevelFrameCLM hf I_part k, fun u ↦
    (ContinuousLinearMap.isPositive_def'.mp
      (isPositive_arFrameCLM (arLevelBessel hf I_part k))).2 (u : H)⟩

/-- Operator norm bound `‖arLevelFrameCLM hB.isWeightedBessel I_part k‖ ≤ B`. -/
theorem norm_arLevelFrameCLM_le (hB : IsWeightedBesselWithBound 𝕜 f w B) (I_part : ℕ → Set ι)
    (k : ℕ) : ‖arLevelFrameCLM hB.isWeightedBessel I_part k‖ ≤ B :=
  ((arLevelAmbientCLM hB.isWeightedBessel I_part k).norm_restrict_le _).trans
    (norm_arFrameCLM_le (isWeightedBesselWithBound_level hB I_part k))

/-- Real quadratic form `RCLike.re ⟪S_k u, u⟫_𝕜` on `↥(arLevelSubspace 𝕜 f I_part k)`. -/
theorem re_inner_arLevelFrameCLM_self (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι)
    (k : ℕ) (u : ↥(arLevelSubspace 𝕜 f I_part k)) :
    RCLike.re ⟪arLevelFrameCLM hf I_part k u, u⟫_𝕜 =
      ∑' i : ↥(I_part k), w i * ‖⟪f i, (u : H)⟫_𝕜‖ ^ 2 := by
  change RCLike.re ⟪arLevelAmbientCLM hf I_part k (u : H), (u : H)⟫_𝕜 = _
  rw [arLevelAmbientCLM_def, re_inner_arFrameCLM_self, norm_arAnalysisCLM_apply_sq]

/-- Lower Loewner bound `(A : 𝕜) • 1 ≤ arLevelFrameCLM` on `↥(arLevelSubspace 𝕜 f I_part k)`. -/
theorem smul_one_le_arLevelFrameCLM (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (k : ℕ) :
    (A : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k)) ≤
      arLevelFrameCLM hf.isWeightedBessel I_part k := by
  rw [ofReal_smul_one_le_iff_lowerFormBoundOn
      (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part k),
    ContinuousLinearMap.lowerFormBoundOn_iff]
  intro u _; rw [re_inner_arLevelFrameCLM_self, level_tsum_eq_total_of_mem hf hO u.2]
  exact hf.lower_le_tsum (u : H)

/-- Upper Loewner bound `arLevelFrameCLM ≤ (B : 𝕜) • 1` on `↥(arLevelSubspace 𝕜 f I_part k)`. -/
theorem arLevelFrameCLM_le_smul_one (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (k : ℕ) :
    arLevelFrameCLM hf.isWeightedBessel I_part k ≤
      (B : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k)) := by
  rw [le_ofReal_smul_one_iff_upperFormBoundOn
      (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part k),
    ContinuousLinearMap.upperFormBoundOn_iff]
  intro u _; rw [re_inner_arLevelFrameCLM_self, level_tsum_eq_total_of_mem hf hO u.2]
  exact hf.tsum_le_upper (u : H)

/-- Topological linear isomorphism `S_k : ↥H_k ≃L[𝕜] ↥H_k` on the `k`-th resolution subspace. -/
def arLevelFrameEquiv (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (k : ℕ) :
    ↥(arLevelSubspace 𝕜 f I_part k) ≃L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k) :=
  coerciveSelfAdjointEquiv (arLevelFrameCLM hf.isWeightedBessel I_part k) hf.lower_pos fun u ↦ by
    rw [re_inner_arLevelFrameCLM_self, level_tsum_eq_total_of_mem hf hO u.2]
    exact hf.lower_le_tsum (u : H)

/-- Definitional equation for the underlying continuous linear map of `arLevelFrameEquiv`. -/
theorem arLevelFrameEquiv_def (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (k : ℕ) :
    (arLevelFrameEquiv hf hO k :
      ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k)) =
      arLevelFrameCLM hf.isWeightedBessel I_part k :=
  coe_coerciveSelfAdjointEquiv _ _ _

@[simp] theorem coe_arLevelFrameEquiv (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (k : ℕ) :
    (arLevelFrameEquiv hf hO k :
      ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k)) =
      arLevelFrameCLM hf.isWeightedBessel I_part k :=
  arLevelFrameEquiv_def hf hO k

@[simp, grind =] theorem arLevelFrameEquiv_apply (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (k : ℕ) (u : ↥(arLevelSubspace 𝕜 f I_part k)) :
    arLevelFrameEquiv hf hO k u = arLevelFrameCLM hf.isWeightedBessel I_part k u :=
  DFunLike.congr_fun (coe_arLevelFrameEquiv hf hO k) u

/-- Uniform operator norm bound `‖S_k⁻¹‖ ≤ A⁻¹` across all resolution levels `k`. -/
theorem norm_arLevelFrameEquiv_symm_le (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (k : ℕ) :
    ‖((arLevelFrameEquiv hf hO k).symm :
      ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k))‖ ≤ A⁻¹ :=
  norm_symm_le_of_coercive (arLevelFrameEquiv hf hO k) hf.lower_pos fun u ↦ by
    rw [arLevelFrameEquiv_apply, re_inner_arLevelFrameCLM_self,
      level_tsum_eq_total_of_mem hf hO u.2]
    exact hf.lower_le_tsum (u : H)

/-- Self-adjointness of `S_k⁻¹ = (arLevelFrameEquiv hf hO k).symm`. -/
theorem isSelfAdjoint_arLevelFrameEquiv_symm (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (k : ℕ) :
    IsSelfAdjoint ((arLevelFrameEquiv hf hO k).symm :
      ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k)) :=
  isSelfAdjoint_symm_of_isSelfAdjoint (arLevelFrameEquiv hf hO k) (by
    rw [coe_arLevelFrameEquiv]; exact isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part k)

/-- Positivity of `S_k⁻¹ = (arLevelFrameEquiv hf hO k).symm`. -/
theorem isPositive_arLevelFrameEquiv_symm (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (k : ℕ) :
    ContinuousLinearMap.IsPositive ((arLevelFrameEquiv hf hO k).symm :
      ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k)) :=
  isPositive_symm_of_isPositive (arLevelFrameEquiv hf hO k)
    (by rw [coe_arLevelFrameEquiv]; exact isPositive_arLevelFrameCLM hf.isWeightedBessel I_part k)

/-- On `arLevelSubspace 𝕜 f I_part k`, `arFrameCLM` agrees with `arLevelAmbientCLM`. -/
theorem arFrameCLM_apply_of_mem_arLevelSubspace (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) {k : ℕ} {x : H}
    (hx : x ∈ arLevelSubspace 𝕜 f I_part k) :
    arFrameCLM hf.isWeightedBessel x = arLevelAmbientCLM hf.isWeightedBessel I_part k x :=
  (hasSum_arLevelAmbientCLM_eq_arFrameCLM hf.isWeightedBessel hf.isIndexPartition x).unique
    (hasSum_single k fun _ hjk ↦
      arLevelAmbientCLM_eq_zero_of_mem_other hf.isWeightedBessel hO hjk.symm hx)

private lemma arFrameCLM_mem_arLevelSubspace (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (k : ℕ) {x : H}
    (hx : x ∈ arLevelSubspace 𝕜 f I_part k) :
    arFrameCLM hf.isWeightedBessel x ∈ arLevelSubspace 𝕜 f I_part k := by
  rw [arFrameCLM_apply_of_mem_arLevelSubspace hf hO hx]
  exact arLevelAmbientCLM_mem_arLevelSubspace hf.isWeightedBessel I_part k x

/-- Block-diagonalization `U ∘ S ∘ U⁻¹ = ⊕_k S_k` of `arFrameCLM` via `arHilbertSumEquiv`. -/
theorem conj_arHilbertSumEquiv_arFrameCLM (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) :
    (arHilbertSumEquiv hf hO : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) ∘L
        arFrameCLM hf.isWeightedBessel ∘L
        ((arHilbertSumEquiv hf hO).symm :
          lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H) =
      lp.mapCLM 2 (fun k ↦ arLevelFrameCLM hf.isWeightedBessel I_part k) hf.upper_pos.le
        (fun k ↦ norm_arLevelFrameCLM_le hf.isWeightedBesselWithBound I_part k) := by
  have hconj := ContinuousLinearMap.conj_hilbertSumEquiv_eq_mapCLM hO.orthogonalFamily
    hf.iSup_arLevelSubspace_orthogonal_eq_bot (arFrameCLM hf.isWeightedBessel)
    (fun k x hx ↦ arFrameCLM_mem_arLevelSubspace hf hO k hx)
  rw [arHilbertSumEquiv_def, hconj]; refine lp.mapCLM_congr (funext fun k ↦ ?_) _ _ _ _
  ext u; exact arFrameCLM_apply_of_mem_arLevelSubspace hf hO u.2

/-- Compatibility `(arFrameEquiv hf).symm u = (arLevelFrameEquiv hf hO k).symm u` on `H_k`. -/
theorem arFrameEquiv_symm_coe_arLevelSubspace (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (k : ℕ) (u : ↥(arLevelSubspace 𝕜 f I_part k)) :
    (arFrameEquiv hf).symm (u : H) = ((arLevelFrameEquiv hf hO k).symm u : H) := by
  refine (arFrameEquiv hf).symm_apply_eq.mpr ?_
  let v := (arLevelFrameEquiv hf hO k).symm u
  have hv : arLevelFrameCLM hf.isWeightedBessel I_part k v = u := by
    rw [← arLevelFrameEquiv_apply hf hO k v, (arLevelFrameEquiv hf hO k).apply_symm_apply]
  calc (u : H) = (arLevelFrameCLM hf.isWeightedBessel I_part k v : H) :=
        congrArg Subtype.val hv.symm
    _ = arLevelAmbientCLM hf.isWeightedBessel I_part k (v : H) := coe_arLevelFrameCLM_apply _ _ k v
    _ = arFrameCLM hf.isWeightedBessel (v : H) :=
        (arFrameCLM_apply_of_mem_arLevelSubspace hf hO v.2).symm
    _ = arFrameEquiv hf (v : H) := (arFrameEquiv_apply hf _).symm

/-- Block-diagonalization `U ∘ S⁻¹ ∘ U⁻¹ = ⊕_k S_k⁻¹` of `(arFrameEquiv hf).symm`. -/
theorem conj_arHilbertSumEquiv_arFrameEquiv_symm (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) :
    (arHilbertSumEquiv hf hO : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) ∘L
        ((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L
        ((arHilbertSumEquiv hf hO).symm :
          lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H) =
      lp.mapCLM 2 (fun k ↦ ((arLevelFrameEquiv hf hO k).symm :
          ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k)))
        (inv_nonneg.mpr hf.lower_pos.le) (fun k ↦ norm_arLevelFrameEquiv_symm_le hf hO k) := by
  have hinv : ∀ k, ∀ x ∈ arLevelSubspace 𝕜 f I_part k,
      ((arFrameEquiv hf).symm : H →L[𝕜] H) x ∈ arLevelSubspace 𝕜 f I_part k := fun k x hx ↦ by
    change (arFrameEquiv hf).symm (⟨x, hx⟩ : ↥(arLevelSubspace 𝕜 f I_part k)).1 ∈ _
    rw [arFrameEquiv_symm_coe_arLevelSubspace hf hO k ⟨x, hx⟩]
    exact ((arLevelFrameEquiv hf hO k).symm ⟨x, hx⟩).2
  have hconj := ContinuousLinearMap.conj_hilbertSumEquiv_eq_mapCLM hO.orthogonalFamily
    hf.iSup_arLevelSubspace_orthogonal_eq_bot ((arFrameEquiv hf).symm : H →L[𝕜] H) hinv
  rw [arHilbertSumEquiv_def, hconj]; refine lp.mapCLM_congr (funext fun k ↦ ?_) _ _ _ _
  ext u; exact arFrameEquiv_symm_coe_arLevelSubspace hf hO k u

end HilbertSumAndLevelOperators

end Papers.arxiv_2608_18879
