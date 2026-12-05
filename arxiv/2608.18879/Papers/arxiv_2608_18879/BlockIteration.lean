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

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Block Operator Representation and Iterative Reconstruction

Block-diagonal and strictly lower-triangular structure under an orthogonal multi-resolution
decomposition, finite-dimensional levelwise eigenbasis diagonalization, and unconditional
geometric convergence of the Richardson iteration (Proposition 2.1), inside
`namespace Papers.«arxiv-2608.18879»`. (The infinite-dimensional spectral counterexample for
Proposition 2.1(i) lives in `Papers.«arxiv-2608.18879».SpectralCounterexample`.)

## Main declarations

- **Unconditional strictly lower-triangular shift representation**:
  `Papers.«arxiv-2608.18879».arLevelShiftCLM`,
  `Papers.«arxiv-2608.18879».arHilbertSumEquiv_comp_apply_zero`,
  `Papers.«arxiv-2608.18879».arHilbertSumEquiv_comp_apply_succ`,
  `Papers.«arxiv-2608.18879».arSubspaceBlock_eq_zero_of_ne_succ`,
  `Papers.«arxiv-2608.18879».arHilbertSumEquiv_comp_single_eq_zero_of_le`.
- **Finite-dimensional levelwise spectral diagonalization**:
  `Papers.«arxiv-2608.18879».arEigenBasis`, `Papers.«arxiv-2608.18879».arEigenvalue`,
  `Papers.«arxiv-2608.18879».arEigenvalue_mem_Icc`,
  `Papers.«arxiv-2608.18879».arLevelAmbientCLM_arEigenBasis_self`,
  `Papers.«arxiv-2608.18879».arLevelAmbientCLM_arEigenBasis_ne`,
  `Papers.«arxiv-2608.18879».arFrameCLM_arEigenBasis`.
- **Richardson iteration (`eqn-90`)**:
  `Papers.«arxiv-2608.18879».isUnit_arFrameCLM_sub`, `Papers.«arxiv-2608.18879».arSubEquiv`,
  `Papers.«arxiv-2608.18879».existsUnique_arFrameCLM_sub_eq`,
  `Papers.«arxiv-2608.18879».arRichardsonSeq`,
  `Papers.«arxiv-2608.18879».sub_arRichardsonSeq_eq`,
  `Papers.«arxiv-2608.18879».norm_sub_arRichardsonSeq_le`,
  `Papers.«arxiv-2608.18879».tendsto_arRichardsonSeq`.

## Source correspondence

Corresponds to Proposition 2.1 (`\label{Prop.1}` and `\label{eqn-90}`, lines 397--491) of
`AR-Frames.tex` (`arXiv:2608.18879v1`):
- Proposition 2.1(i), block-diagonal `S` and strictly lower-triangular `T`:
  `conj_arHilbertSumEquiv_arFrameCLM`, `arLevelShiftCLM`, `arHilbertSumEquiv_comp_apply_zero`,
  `arHilbertSumEquiv_comp_apply_succ`, `arSubspaceBlock_eq_zero_of_ne_succ`.
- Proposition 2.1(i), eigenvector-basis diagonalization under finite-dimensional levels:
  `arEigenBasis`, `arEigenvalue`, `arLevelAmbientCLM_arEigenBasis_self`,
  `arLevelAmbientCLM_arEigenBasis_ne`, `arFrameCLM_arEigenBasis`.
- Proposition 2.1(ii), unconditional Richardson iteration (`\label{eqn-90}`):
  `isUnit_arFrameCLM_sub`, `arSubEquiv`, `arRichardsonSeq`, `norm_sub_arRichardsonSeq_le`,
  `tendsto_arRichardsonSeq`.
- Note on Proposition 2.1(i) (`README.md#formalization-notes`, Note 1): invoking the spectral
  theorem on each `S_k` holds when every `H_k` is finite-dimensional (`arEigenBasis`) but fails
  in general when `H_0` is infinite-dimensional (`not_exists_hilbertBasis_diag_ce1Frame` in
  `SpectralCounterexample.lean`).
-/

public noncomputable section

namespace Papers.arxiv_2608_18879

open Function Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

/-! ### 1. Unconditional Block-Shift and Strictly Lower-Triangular Structure -/

section BlockLowerTriangular

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {f : ι → H} {w : ι → ℝ} {I_part : ℕ → Set ι} {A B : ℝ}

/-- Levelwise shift operator `T_k := T|_{H_k} : ↥H_k →L[𝕜] ↥H_{k+1}` induced by an operator
`T : H →L[𝕜] H` mapping each level subspace `H_k` into `H_{k+1}`. -/
def arLevelShiftCLM {T : H →L[𝕜] H}
    (hT : ∀ k : ℕ, ∀ x ∈ arLevelSubspace 𝕜 f I_part k, T x ∈ arLevelSubspace 𝕜 f I_part (k + 1))
    (k : ℕ) :
    ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part (k + 1)) :=
  (T.comp (arLevelSubspace 𝕜 f I_part k).subtypeL).codRestrict
    (arLevelSubspace 𝕜 f I_part (k + 1)) fun u ↦ hT k u u.2

/-- Definitional equation for `arLevelShiftCLM`. -/
theorem arLevelShiftCLM_def {T : H →L[𝕜] H}
    (hT : ∀ k : ℕ, ∀ x ∈ arLevelSubspace 𝕜 f I_part k, T x ∈ arLevelSubspace 𝕜 f I_part (k + 1))
    (k : ℕ) : arLevelShiftCLM hT k = (T.comp (arLevelSubspace 𝕜 f I_part k).subtypeL).codRestrict
      (arLevelSubspace 𝕜 f I_part (k + 1)) fun u ↦ hT k u u.2 := by
  rfl

@[simp, grind =] theorem coe_arLevelShiftCLM_apply {T : H →L[𝕜] H}
    (hT : ∀ k : ℕ, ∀ x ∈ arLevelSubspace 𝕜 f I_part k, T x ∈ arLevelSubspace 𝕜 f I_part (k + 1))
    (k : ℕ) (u : ↥(arLevelSubspace 𝕜 f I_part k)) :
    (arLevelShiftCLM hT k u : H) = T (u : H) := by
  rfl

/-- Operator norm bound `‖arLevelShiftCLM hT k‖ ≤ ‖T‖`. -/
theorem norm_arLevelShiftCLM_le {T : H →L[𝕜] H}
    (hT : ∀ k : ℕ, ∀ x ∈ arLevelSubspace 𝕜 f I_part k, T x ∈ arLevelSubspace 𝕜 f I_part (k + 1))
    (k : ℕ) : ‖arLevelShiftCLM hT k‖ ≤ ‖T‖ :=
  opNorm_le_bound _ (norm_nonneg T) fun u ↦ by
    simpa only [← Submodule.norm_coe, coe_arLevelShiftCLM_apply] using T.le_opNorm (u : H)

section CompleteBlockShift

variable [CompleteSpace H]

private lemma hasSum_arHilbertSumEquiv_comp_coord (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (T : H →L[𝕜] H)
    (v : lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) (j : ℕ) :
    HasSum (fun m : ℕ ↦ (arLevelSubspace 𝕜 f I_part j).orthogonalProjectionOnto (T (v m : H)))
      (((arHilbertSumEquiv hf hO : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) ∘L T ∘L
        ((arHilbertSumEquiv hf hO).symm :
          lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H)) v j) := by
  have hsum_v : HasSum (fun m : ℕ ↦ (v m : H)) ((arHilbertSumEquiv hf hO).symm v) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      hasSum_coe_arHilbertSumEquiv hf hO ((arHilbertSumEquiv hf hO).symm v)
  have hsum_T : HasSum (fun m : ℕ ↦ T (v m : H)) (T ((arHilbertSumEquiv hf hO).symm v)) :=
    hsum_v.map T.toLinearMap T.continuous
  have hproj : HasSum (fun m : ℕ ↦
      (arLevelSubspace 𝕜 f I_part j).orthogonalProjectionOnto (T (v m : H)))
      ((arLevelSubspace 𝕜 f I_part j).orthogonalProjectionOnto
        (T ((arHilbertSumEquiv hf hO).symm v))) :=
    hsum_T.map (arLevelSubspace 𝕜 f I_part j).orthogonalProjectionOnto.toLinearMap
      (arLevelSubspace 𝕜 f I_part j).orthogonalProjectionOnto.continuous
  have heq : (((arHilbertSumEquiv hf hO : H →L[𝕜]
      lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) ∘L T ∘L
      ((arHilbertSumEquiv hf hO).symm :
        lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H)) v) j =
      (arLevelSubspace 𝕜 f I_part j).orthogonalProjectionOnto
        (T ((arHilbertSumEquiv hf hO).symm v)) := by
    change arHilbertSumEquiv hf hO (T ((arHilbertSumEquiv hf hO).symm v)) j = _
    exact arHilbertSumEquiv_apply_coord hf hO _ j
  exact heq ▸ hproj

/-- Under `arHilbertSumEquiv`, the `0`-th block row of a level-shifting operator `T` vanishes. -/
theorem arHilbertSumEquiv_comp_apply_zero
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {T : H →L[𝕜] H}
    (hT : ∀ k : ℕ, ∀ x ∈ arLevelSubspace 𝕜 f I_part k, T x ∈ arLevelSubspace 𝕜 f I_part (k + 1))
    (v : lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) :
    (((arHilbertSumEquiv hf hO : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) ∘L T ∘L
      ((arHilbertSumEquiv hf hO).symm :
        lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H)) v) 0 = 0 := by
  have h0 := hasSum_arHilbertSumEquiv_comp_coord hf hO T v 0
  have hzero : (fun m : ℕ ↦
      (arLevelSubspace 𝕜 f I_part 0).orthogonalProjectionOnto (T (v m : H))) = 0 := by
    ext1 m
    have hortho := (isOrthogonalLevelDecomp_iff.mp hO) (Nat.zero_ne_add_one m).symm
    exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (Submodule.isOrtho_iff_le.mp hortho (hT m (v m : H) (v m).2))
  rw [hzero] at h0
  exact h0.unique hasSum_zero

/-- Under `arHilbertSumEquiv`, coordinate `k + 1` of `(U ∘L T ∘L U⁻¹) v` is
`arLevelShiftCLM hT k (v k)`. -/
theorem arHilbertSumEquiv_comp_apply_succ
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {T : H →L[𝕜] H}
    (hT : ∀ k : ℕ, ∀ x ∈ arLevelSubspace 𝕜 f I_part k, T x ∈ arLevelSubspace 𝕜 f I_part (k + 1))
    (v : lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) (k : ℕ) :
    (((arHilbertSumEquiv hf hO : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) ∘L T ∘L
      ((arHilbertSumEquiv hf hO).symm :
        lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H)) v) (k + 1) =
      arLevelShiftCLM hT k (v k) := by
  have hsum := hasSum_arHilbertSumEquiv_comp_coord hf hO T v (k + 1)
  have hfn : (fun m : ℕ ↦
      (arLevelSubspace 𝕜 f I_part (k + 1)).orthogonalProjectionOnto (T (v m : H))) =
      fun m : ℕ ↦ if m = k then arLevelShiftCLM hT k (v k) else 0 := by
    ext1 m
    rcases eq_or_ne m k with rfl | hmk
    · simp only [↓reduceIte]
      ext
      simp only [Submodule.coe_orthogonalProjectionOnto_apply, coe_arLevelShiftCLM_apply]
      exact Submodule.starProjection_eq_self_iff.mpr (hT m (v m : H) (v m).2)
    · simp only [hmk, ↓reduceIte]
      exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (Submodule.isOrtho_iff_le.mp
          ((isOrthogonalLevelDecomp_iff.mp hO) (fun h ↦ hmk (Nat.succ.inj h)))
          (hT m (v m : H) (v m).2))
  rw [hfn] at hsum
  exact hsum.unique (hasSum_ite_eq k (arLevelShiftCLM hT k (v k)))

/-- Every `(j, k)` subspace block of `T` vanishes when `j ≠ k + 1`. -/
theorem arSubspaceBlock_eq_zero_of_ne_succ (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {T : H →L[𝕜] H}
    (hT : ∀ k : ℕ, ∀ x ∈ arLevelSubspace 𝕜 f I_part k, T x ∈ arLevelSubspace 𝕜 f I_part (k + 1))
    {j k : ℕ} (hjk : j ≠ k + 1) :
    (arLevelSubspace 𝕜 f I_part j).subtypeL.adjoint ∘L T ∘L
      (arLevelSubspace 𝕜 f I_part k).subtypeL = 0 :=
  ContinuousLinearMap.subspaceBlock_eq_zero_of_mapsTo_of_isOrtho T
    ((isOrthogonalLevelDecomp_iff.mp hO) hjk) (hT k)

/-- All diagonal and upper-triangular subspace blocks `(j, k)` with `j ≤ k` of `T` vanish. -/
theorem arSubspaceBlock_eq_zero_of_le (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {T : H →L[𝕜] H}
    (hT : ∀ k : ℕ, ∀ x ∈ arLevelSubspace 𝕜 f I_part k, T x ∈ arLevelSubspace 𝕜 f I_part (k + 1))
    {j k : ℕ} (hjk : j ≤ k) :
    (arLevelSubspace 𝕜 f I_part j).subtypeL.adjoint ∘L T ∘L
      (arLevelSubspace 𝕜 f I_part k).subtypeL = 0 :=
  arSubspaceBlock_eq_zero_of_ne_succ hO hT (Nat.ne_of_lt (Nat.lt_succ_of_le hjk))

/-- Under `arHilbertSumEquiv`, `T` sends level-`k` vectors strictly to level `k + 1` (zero on
`j ≠ k + 1`, and in particular on all `j ≤ k`). -/
theorem arHilbertSumEquiv_comp_single_eq_zero_of_le (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) {T : H →L[𝕜] H}
    (hT : ∀ k : ℕ, ∀ x ∈ arLevelSubspace 𝕜 f I_part k, T x ∈ arLevelSubspace 𝕜 f I_part (k + 1))
    {j k : ℕ} (hjk : j ≤ k) (u : ↥(arLevelSubspace 𝕜 f I_part k)) :
    (((arHilbertSumEquiv hf hO : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) ∘L T ∘L
      ((arHilbertSumEquiv hf hO).symm :
        lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H)) (lp.single 2 k u)) j = 0 := by
  rcases j with _ | j
  · exact arHilbertSumEquiv_comp_apply_zero hf hO hT (lp.single 2 k u)
  · rw [arHilbertSumEquiv_comp_apply_succ hf hO hT]
    have hjne : j ≠ k := Nat.ne_of_lt (Nat.lt_of_succ_le hjk)
    have hcoord : (lp.single 2 k u : ∀ m, ↥(arLevelSubspace 𝕜 f I_part m)) j = 0 :=
      lp.single_apply_ne (E := fun m ↦ ↥(arLevelSubspace 𝕜 f I_part m)) 2 k u hjne
    change arLevelShiftCLM hT j
      ((lp.single 2 k u : ∀ m, ↥(arLevelSubspace 𝕜 f I_part m)) j) = 0
    rw [hcoord, map_zero]

end CompleteBlockShift

end BlockLowerTriangular

/-! ### 2. Finite-Dimensional Levelwise Spectral Diagonalization -/

section FiniteDimSpectralBasis

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {f : ι → H} {w : ι → ℝ} {I_part : ℕ → Set ι} {A B : ℝ}

private def arLevelVec (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι)
    [∀ k : ℕ, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)]
    (p : Σ k : ℕ, Fin (Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))) : H :=
  ((isSelfAdjoint_arLevelFrameCLM hf I_part p.1).isSymmetric.eigenvectorBasis
    (rfl : Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part p.1) = _) p.2 : H)

private lemma arLevelVec_orthonormal (hf : IsWeightedBessel 𝕜 f w) (I_part : ℕ → Set ι)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    [∀ k : ℕ, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)] :
    Orthonormal 𝕜 (arLevelVec hf I_part) := by
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · exact ((isSelfAdjoint_arLevelFrameCLM hf I_part p.1).isSymmetric.eigenvectorBasis
      rfl).orthonormal.norm_eq_one p.2
  · rcases eq_or_ne p.1 q.1 with h1 | h1
    · rcases p with ⟨k, i⟩
      rcases q with ⟨k', j⟩
      dsimp only at h1
      subst h1
      have hij : i ≠ j := fun h ↦ hpq (by subst h; rfl)
      exact ((isSelfAdjoint_arLevelFrameCLM hf I_part k).isSymmetric.eigenvectorBasis
        rfl).orthonormal.inner_eq_zero hij
    · exact ((isOrthogonalLevelDecomp_iff.mp hO) h1).inner_eq
        ((isSelfAdjoint_arLevelFrameCLM hf I_part p.1).isSymmetric.eigenvectorBasis rfl p.2).2
        ((isSelfAdjoint_arLevelFrameCLM hf I_part q.1).isSymmetric.eigenvectorBasis rfl q.2).2

private lemma arLevelVec_span_orthogonal_eq_bot (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    [∀ k : ℕ, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)] :
    (Submodule.span 𝕜 (Set.range (arLevelVec hf.isWeightedBessel I_part)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx_ortho : ∀ k : ℕ, x ∈ (arLevelSubspace 𝕜 f I_part k)ᗮ := by
    intro k
    let bk := (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part k).isSymmetric
      |>.eigenvectorBasis (rfl : Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part k) = _)
    let u := (arLevelSubspace 𝕜 f I_part k).orthogonalProjectionOnto x
    have hu_inner :
        ∀ i : Fin (Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)), ⟪bk i, u⟫_𝕜 = 0 := by
      intro i
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact (Submodule.mem_orthogonal _ _).mp hx (arLevelVec hf.isWeightedBessel I_part ⟨k, i⟩)
        (Submodule.subset_span ⟨⟨k, i⟩, rfl⟩)
    have hu0 : u = 0 := bk.repr.injective (PiLp.ext fun i ↦ by
      simp [bk.repr_apply_apply, hu_inner i])
    exact (Submodule.orthogonalProjectionOnto_eq_zero_iff (v := x)).mp hu0
  have hx_sup : x ∈ (⨆ k : ℕ, arLevelSubspace 𝕜 f I_part k)ᗮ :=
    Submodule.iInf_orthogonal (arLevelSubspace 𝕜 f I_part) ▸
      (Submodule.mem_iInf fun k ↦ (arLevelSubspace 𝕜 f I_part k)ᗮ).mpr hx_ortho
  rwa [hf.iSup_arLevelSubspace_orthogonal_eq_bot] at hx_sup

/-- Orthonormal Hilbert basis of `H` obtained as the union of eigenvector orthonormal bases of all
level frame operators `S_k`, when every resolution subspace `arLevelSubspace 𝕜 f I_part k` is
finite-dimensional. -/
def arEigenBasis (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    [∀ k : ℕ, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)] :
    HilbertBasis (Σ k : ℕ, Fin (Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))) 𝕜 H :=
  HilbertBasis.mkOfOrthogonalEqBot (arLevelVec_orthonormal hf.isWeightedBessel I_part hO)
    (arLevelVec_span_orthogonal_eq_bot hf)

@[simp, grind =] theorem arEigenBasis_apply (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    [∀ k : ℕ, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)]
    (p : Σ k : ℕ, Fin (Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))) :
    arEigenBasis hf hO p =
      (((isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part p.1).isSymmetric.eigenvectorBasis
        rfl p.2 : ↥(arLevelSubspace 𝕜 f I_part p.1)) : H) := by
  unfold arEigenBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

/-- Every basis vector `arEigenBasis hf hO ⟨k, i⟩` belongs to `arLevelSubspace 𝕜 f I_part k`. -/
theorem arEigenBasis_mem_arLevelSubspace (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    [∀ k : ℕ, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)]
    (p : Σ k : ℕ, Fin (Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))) :
    arEigenBasis hf hO p ∈ arLevelSubspace 𝕜 f I_part p.1 := by
  rw [arEigenBasis_apply]
  exact SetLike.coe_mem _

/-- Real eigenvalue `σ_i^{(k)}` associated to `arEigenBasis hf hO ⟨k, i⟩`. -/
def arEigenvalue (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    [∀ k : ℕ, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)]
    (p : Σ k : ℕ, Fin (Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))) : ℝ :=
  (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part p.1).isSymmetric.eigenvalues rfl p.2

/-- Definitional equation for `arEigenvalue`. -/
theorem arEigenvalue_def (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    [∀ k : ℕ, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)]
    (p : Σ k : ℕ, Fin (Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))) :
    arEigenvalue hf p =
      (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part p.1).isSymmetric.eigenvalues
        rfl p.2 := by
  rfl

/-- Every eigenvalue `arEigenvalue hf p` lies in `[A, B]`. -/
theorem arEigenvalue_mem_Icc (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    [∀ k : ℕ, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)]
    (p : Σ k : ℕ, Fin (Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))) :
    A ≤ arEigenvalue hf p ∧ arEigenvalue hf p ≤ B := by
  let bk := (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part p.1).isSymmetric
    |>.eigenvectorBasis (rfl : Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part p.1) = _)
  let u := bk p.2
  have hnorm : ‖(u : H)‖ = 1 := bk.orthonormal.norm_eq_one p.2
  have heig : arLevelFrameCLM hf.isWeightedBessel I_part p.1 u = (arEigenvalue hf p : 𝕜) • u :=
    (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part p.1).isSymmetric
      |>.apply_eigenvectorBasis rfl p.2
  have hquad : RCLike.re ⟪arLevelFrameCLM hf.isWeightedBessel I_part p.1 u, u⟫_𝕜 =
      arEigenvalue hf p := by
    rw [heig, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
      ← Submodule.norm_coe u, hnorm, one_pow, mul_one]
  have hre : RCLike.re ⟪arLevelFrameCLM hf.isWeightedBessel I_part p.1 u, u⟫_𝕜 =
      ∑' i : ι, w i * ‖⟪f i, (u : H)⟫_𝕜‖ ^ 2 := by
    rw [re_inner_arLevelFrameCLM_self, level_tsum_eq_total_of_mem hf hO u.2]
  have hlo := hf.lower_le_tsum (u : H)
  have hup := hf.tsum_le_upper (u : H)
  rw [hnorm, one_pow, mul_one] at hlo hup
  rw [← hquad, hre]
  exact ⟨hlo, hup⟩

/-- Every eigenvalue `arEigenvalue hf p` is strictly positive. -/
theorem arEigenvalue_pos (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    [∀ k : ℕ, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)]
    (p : Σ k : ℕ, Fin (Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))) :
    0 < arEigenvalue hf p :=
  hf.lower_pos.trans_le (arEigenvalue_mem_Icc hf hO p).1

/-- Diagonal action of `S_{p.1}` on its own eigenvector `arEigenBasis hf hO p`. -/
theorem arLevelAmbientCLM_arEigenBasis_self (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    [∀ k : ℕ, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)]
    (p : Σ k : ℕ, Fin (Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))) :
    arLevelAmbientCLM hf.isWeightedBessel I_part p.1 (arEigenBasis hf hO p) =
      (arEigenvalue hf p : 𝕜) • arEigenBasis hf hO p := by
  let u := (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part p.1).isSymmetric
    |>.eigenvectorBasis (rfl : Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part p.1) = _) p.2
  have heig : arLevelFrameCLM hf.isWeightedBessel I_part p.1 u = (arEigenvalue hf p : 𝕜) • u :=
    (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part p.1).isSymmetric
      |>.apply_eigenvectorBasis rfl p.2
  rw [arEigenBasis_apply]
  change arLevelAmbientCLM hf.isWeightedBessel I_part p.1 (u : H) =
    (arEigenvalue hf p : 𝕜) • (u : H)
  rw [← coe_arLevelFrameCLM_apply, heig, SetLike.val_smul]

/-- Off-level annihilation: `S_k (arEigenBasis hf hO p) = 0` when `k ≠ p.1`. -/
theorem arLevelAmbientCLM_arEigenBasis_ne (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    [∀ k : ℕ, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)]
    {k : ℕ} {p : Σ j : ℕ, Fin (Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part j))} (hkp : k ≠ p.1) :
    arLevelAmbientCLM hf.isWeightedBessel I_part k (arEigenBasis hf hO p) = 0 :=
  arLevelAmbientCLM_eq_zero_of_mem_other hf.isWeightedBessel hO hkp.symm
    (arEigenBasis_mem_arLevelSubspace hf hO p)

/-- Full frame operator `S` acts diagonally on `arEigenBasis hf hO`. -/
theorem arFrameCLM_arEigenBasis (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    [∀ k : ℕ, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)]
    (p : Σ k : ℕ, Fin (Module.finrank 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))) :
    arFrameCLM hf.isWeightedBessel (arEigenBasis hf hO p) =
      (arEigenvalue hf p : 𝕜) • arEigenBasis hf hO p := by
  rw [arFrameCLM_apply_of_mem_arLevelSubspace hf hO (arEigenBasis_mem_arLevelSubspace hf hO p)]
  exact arLevelAmbientCLM_arEigenBasis_self hf hO p

end FiniteDimSpectralBasis

/-! ### 3. Unconditional Richardson Iteration for `(S - T) u = x` -/

section RichardsonIteration

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {f : ι → H} {w : ι → ℝ} {I_part : ℕ → Set ι} {A B : ℝ}

/-- When `‖S⁻¹ ∘L T‖ < 1`, the operator `S - T` is a unit in `H →L[𝕜] H`. -/
theorem isUnit_arFrameCLM_sub (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (T : H →L[𝕜] H)
    (hρ : ‖((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T‖ < 1) :
    IsUnit (arFrameCLM hf.isWeightedBessel - T) := by
  have hu1 : IsUnit (1 - ((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T) :=
    isUnit_one_sub_of_norm_lt_one hρ
  have huS : IsUnit (arFrameEquiv hf : H →L[𝕜] H) :=
    ⟨⟨(arFrameEquiv hf : H →L[𝕜] H), ((arFrameEquiv hf).symm : H →L[𝕜] H),
      by
        ext x
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
          (arFrameEquiv hf).apply_symm_apply, one_apply_eq_self],
      by
        ext x
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
          (arFrameEquiv hf).symm_apply_apply, one_apply_eq_self]⟩, rfl⟩
  have hfac : arFrameCLM hf.isWeightedBessel - T =
      (arFrameEquiv hf : H →L[𝕜] H) * (1 - ((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T) := by
    rw [mul_sub, mul_one, coe_arFrameEquiv, ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.comp_assoc, arFrameCLM_comp_arFrameEquiv_symm,
      ContinuousLinearMap.id_comp]
  rw [hfac]
  exact huS.mul hu1

/-- Continuous linear equivalence `S - T : H ≃L[𝕜] H` when `‖S⁻¹ ∘L T‖ < 1`. -/
def arSubEquiv (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (T : H →L[𝕜] H)
    (hρ : ‖((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T‖ < 1) : H ≃L[𝕜] H :=
  let hbij := ContinuousLinearMap.isUnit_iff_bijective.mp (isUnit_arFrameCLM_sub hf T hρ)
  ContinuousLinearEquiv.ofBijective (arFrameCLM hf.isWeightedBessel - T)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

/-- Definitional equation for the underlying continuous linear map of `arSubEquiv`. -/
theorem arSubEquiv_def (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (T : H →L[𝕜] H)
    (hρ : ‖((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T‖ < 1) :
    (arSubEquiv hf T hρ : H →L[𝕜] H) = arFrameCLM hf.isWeightedBessel - T := by
  ext x
  rfl

@[simp, grind =] theorem arSubEquiv_apply (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (T : H →L[𝕜] H) (hρ : ‖((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T‖ < 1) (x : H) :
    arSubEquiv hf T hρ x = arFrameCLM hf.isWeightedBessel x - T x := by
  rfl

/-- Existence and uniqueness of the solution `u = (S - T)⁻¹ x` to `(S - T) u = x`. -/
theorem existsUnique_arFrameCLM_sub_eq (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (T : H →L[𝕜] H) (hρ : ‖((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T‖ < 1) (x : H) :
    ∃! u : H, (arFrameCLM hf.isWeightedBessel - T) u = x :=
  ⟨(arSubEquiv hf T hρ).symm x, (arSubEquiv hf T hρ).apply_symm_apply x,
    fun _ hy ↦ ((arSubEquiv hf T hρ).symm_apply_eq.mpr hy.symm).symm⟩

/-- Richardson (Picard) iteration sequence `u_0 = 0`, `u_{n+1} = u_n + S⁻¹ (x - (S - T) u_n)`. -/
def arRichardsonSeq (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (T : H →L[𝕜] H) (x : H) :
    ℕ → H
  | 0 => 0
  | n + 1 => arRichardsonSeq hf T x n +
      (arFrameEquiv hf).symm (x - (arFrameCLM hf.isWeightedBessel - T) (arRichardsonSeq hf T x n))

@[simp, grind =] theorem arRichardsonSeq_zero (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (T : H →L[𝕜] H) (x : H) : arRichardsonSeq hf T x 0 = 0 := by
  rfl

@[simp, grind =] theorem arRichardsonSeq_succ (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (T : H →L[𝕜] H) (x : H) (n : ℕ) :
    arRichardsonSeq hf T x (n + 1) = arRichardsonSeq hf T x n +
      (arFrameEquiv hf).symm
        (x - (arFrameCLM hf.isWeightedBessel - T) (arRichardsonSeq hf T x n)) := by
  rfl

/-- Exact error propagation identity `u - u_n = (S⁻¹ ∘L T)^n u` for `u = (S - T)⁻¹ x`. -/
theorem sub_arRichardsonSeq_eq (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (T : H →L[𝕜] H)
    (hρ : ‖((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T‖ < 1) (x : H) (n : ℕ) :
    (arSubEquiv hf T hρ).symm x - arRichardsonSeq hf T x n =
      ((((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T) ^ n) ((arSubEquiv hf T hρ).symm x) := by
  let u := (arSubEquiv hf T hρ).symm x
  have hu : (arFrameCLM hf.isWeightedBessel - T) u = x := (arSubEquiv hf T hρ).apply_symm_apply x
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep : arRichardsonSeq hf T x (n + 1) =
          (arFrameEquiv hf).symm x +
            ((arFrameEquiv hf).symm : H →L[𝕜] H) (T (arRichardsonSeq hf T x n)) := by
        rw [arRichardsonSeq_succ, sub_apply, map_sub, map_sub, ContinuousLinearEquiv.coe_coe]
        have hS : (arFrameEquiv hf).symm
            (arFrameCLM hf.isWeightedBessel (arRichardsonSeq hf T x n)) =
            arRichardsonSeq hf T x n := by
          rw [← arFrameEquiv_apply hf, (arFrameEquiv hf).symm_apply_apply]
        rw [hS]
        abel
      have hu_eq : u = (arFrameEquiv hf).symm x + ((arFrameEquiv hf).symm : H →L[𝕜] H) (T u) := by
        calc u = (arFrameEquiv hf).symm (arFrameCLM hf.isWeightedBessel u) := by
              rw [← arFrameEquiv_apply hf, (arFrameEquiv hf).symm_apply_apply]
          _ = (arFrameEquiv hf).symm (x + T u) := by rw [← hu, sub_apply]; abel_nf
          _ = (arFrameEquiv hf).symm x + ((arFrameEquiv hf).symm : H →L[𝕜] H) (T u) := by
              rw [map_add, ContinuousLinearEquiv.coe_coe]
      calc u - arRichardsonSeq hf T x (n + 1)
          = ((arFrameEquiv hf).symm : H →L[𝕜] H) (T u) -
              ((arFrameEquiv hf).symm : H →L[𝕜] H) (T (arRichardsonSeq hf T x n)) := by
            rw [hstep]; nth_rw 1 [hu_eq]; abel
        _ = (((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T) (u - arRichardsonSeq hf T x n) := by
            rw [ContinuousLinearMap.comp_apply, map_sub, map_sub]
        _ = ((((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T) ^ (n + 1)) u := by
            dsimp only [u]
            rw [ih, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']

/-- Geometric error estimate `‖u - u_n‖ ≤ ‖S⁻¹ ∘L T‖ ^ n * ‖u‖`. -/
theorem norm_sub_arRichardsonSeq_le (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (T : H →L[𝕜] H)
    (hρ : ‖((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T‖ < 1) (x : H) (n : ℕ) :
    ‖(arSubEquiv hf T hρ).symm x - arRichardsonSeq hf T x n‖ ≤
      ‖((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T‖ ^ n * ‖(arSubEquiv hf T hρ).symm x‖ := by
  rw [sub_arRichardsonSeq_eq hf T hρ x n]
  refine (((((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T) ^ n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  cases n with
  | zero => rw [pow_zero, ContinuousLinearMap.one_def]; exact norm_id_le
  | succ n => exact norm_pow_le' _ (Nat.succ_pos n)

/-- Norm convergence of the Richardson iteration `arRichardsonSeq hf T x n → (S - T)⁻¹ x`. -/
theorem tendsto_arRichardsonSeq (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (T : H →L[𝕜] H)
    (hρ : ‖((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L T‖ < 1) (x : H) :
    Tendsto (arRichardsonSeq hf T x) atTop (𝓝 ((arSubEquiv hf T hρ).symm x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa only [norm_sub_rev] using norm_sub_arRichardsonSeq_le hf T hρ x n) ?_
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hρ).mul_const
      ‖(arSubEquiv hf T hρ).symm x‖

end RichardsonIteration

end Papers.arxiv_2608_18879
