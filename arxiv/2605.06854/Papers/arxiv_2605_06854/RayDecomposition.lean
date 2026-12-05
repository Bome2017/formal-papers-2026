module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Simplicial
   Regularizability of the Pseudo-Moment Cone and Carathéodory-Type Atomic Decomposition of
   Moment Matrices", arXiv:2605.06854, https://arxiv.org/abs/2605.06854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_06854.SpectrahedralFaces

/-!
# Carathéodory-Type Randomized Extreme-Ray Decomposition Algorithm

This module formalizes Algorithm 1 (`\label{alg:intro:extremeray-decomp}`), the closed-form step
size formula (`\eqref{eq:ray:closed-form-tk}`), deterministic strict rank/face-dimension drop and
finite termination, and Theorem 3 (`\label{thm:ray:correctness}`, probability-one extreme-ray
correctness under independent absolutely continuous random probe matrices) of Kang and Yang
(`arXiv:2605.06854v1`, Sections 1, 5.1, and 5.3) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.06854».rayDecompMinimizerSet`,
  `Papers.«arxiv-2605.06854».rayDecompMinimizer`, `Papers.«arxiv-2605.06854».rayDecompStepSize`,
  `Papers.«arxiv-2605.06854».rayDecompStepSet_eq_Icc_and_pos`,
  `Papers.«arxiv-2605.06854».rank_and_minFace_finrank_lt_rayDecompStep`: linear-SDP subproblem
  minimizers, step-size interval `[0, t_k]`, and strict rank and minimal-face dimension decrease.
- `Papers.«arxiv-2605.06854».maxEigenvalue`,
  `Papers.«arxiv-2605.06854».rayDecompStepSize_eq_inv_maxEigenvalue`: closed-form step size
  `t_k = (λ_max(X̃^{-1/2} M̃ X̃^{-1/2}))⁻¹` (`\eqref{eq:ray:closed-form-tk}`).
- `Papers.«arxiv-2605.06854».rayDecompState`, `Papers.«arxiv-2605.06854».rayDecompRay`,
  `Papers.«arxiv-2605.06854».rayDecompWeight`, `Papers.«arxiv-2605.06854».rayDecompLength`,
  `Papers.«arxiv-2605.06854».rayDecompLength_spec`,
  `Papers.«arxiv-2605.06854».rayDecompLength_pos_of_ne_zero`,
  `Papers.«arxiv-2605.06854».eq_sum_rayDecomp_and_weight_pos`,
  `Papers.«arxiv-2605.06854».ae_rayDecomp_extremeRays`: Algorithm 1 iterates, deterministic finite
  termination in at most `rank(X)` steps, and probability-one extreme-ray decomposition.

## Source correspondence

- `sections/introduction.tex`: `\label{alg:intro:extremeray-decomp}`, `\eqref{eq:intro:Mk}`,
  `\eqref{eq:intro:tk}`.
- `sections/raydecomp.tex`: `\label{thm:ray:correctness}`, `\eqref{eq:ray:closed-form-tk}`.

-/

@[expose] public section

namespace Papers.arxiv_2605_06854

open MeasureTheory ProbabilityTheory
open scoped Matrix Topology

/-! ### Extreme-ray decomposition algorithm and closed-form step size -/

section RayDecompositionAlgorithm

/-- Set of linear-SDP minimizers `argmin_{Y ∈ traceOneSlice(minFace(X, C))} ⟪B₀, Y⟫` at a state `X`
with probe matrix `B₀`. -/
noncomputable def rayDecompMinimizerSet {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι))
    (X B₀ : Matrix.SymmFrobenius ι) : Set (Matrix.SymmFrobenius ι) :=
  {M ∈ traceOneSlice (C.minFace X : PointedCone ℝ (Matrix.SymmFrobenius ι)) |
    ∀ Y ∈ traceOneSlice (C.minFace X : PointedCone ℝ (Matrix.SymmFrobenius ι)),
      inner ℝ B₀ M ≤ inner ℝ B₀ Y}

/-- Definitional formula for `rayDecompMinimizerSet`. -/
lemma rayDecompMinimizerSet_def {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι)) (X B₀ : Matrix.SymmFrobenius ι) :
    rayDecompMinimizerSet C X B₀ =
      {M ∈ traceOneSlice (C.minFace X : PointedCone ℝ (Matrix.SymmFrobenius ι)) |
        ∀ Y ∈ traceOneSlice (C.minFace X : PointedCone ℝ (Matrix.SymmFrobenius ι)),
          inner ℝ B₀ M ≤ inner ℝ B₀ Y} := rfl

@[simp, grind =]
lemma mem_rayDecompMinimizerSet_iff {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} {X B₀ M : Matrix.SymmFrobenius ι} :
    M ∈ rayDecompMinimizerSet C X B₀ ↔
      M ∈ traceOneSlice (C.minFace X : PointedCone ℝ (Matrix.SymmFrobenius ι)) ∧
        ∀ Y ∈ traceOneSlice (C.minFace X : PointedCone ℝ (Matrix.SymmFrobenius ι)),
          inner ℝ B₀ M ≤ inner ℝ B₀ Y := Iff.rfl

/-- For any spectrahedral cone `C`, any nonzero `X ∈ C`, and any `B₀`, the linear-SDP minimizer
set `rayDecompMinimizerSet C X B₀` is nonempty. -/
theorem nonempty_rayDecompMinimizerSet {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {X : Matrix.SymmFrobenius ι} (hXC : X ∈ C) (hX0 : X ≠ 0) (B₀ : Matrix.SymmFrobenius ι) :
    (rayDecompMinimizerSet C X B₀).Nonempty := by
  let F : PointedCone ℝ (Matrix.SymmFrobenius ι) := (C.minFace X : PointedCone ℝ _)
  have hF_spec : IsSpectrahedralCone F := isSpectrahedralCone_of_isFaceOf hC (C.isFaceOf_minFace X)
  have hcont : ContinuousOn (fun Y : Matrix.SymmFrobenius ι ↦ inner ℝ B₀ Y) (traceOneSlice F) :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨M, hM, hmin⟩ :=
    (isCompact_traceOneSlice hF_spec.le_psdCone hF_spec.isClosed).exists_isMinOn
      (nonempty_traceOneSlice_of_ne_zero hF_spec.le_psdCone (PointedCone.mem_minFace hXC) hX0) hcont
  exact ⟨M, hM, fun Y hY ↦ hmin hY⟩

/-- Selected minimizer `M_k` of `⟪B₀, ·⟫` over `traceOneSlice (C.minFace X)`, equal to `0` when
the minimizer set is empty. -/
noncomputable def rayDecompMinimizer {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι))
    (X B₀ : Matrix.SymmFrobenius ι) : Matrix.SymmFrobenius ι := by
  classical
  exact if h : (rayDecompMinimizerSet C X B₀).Nonempty then h.some else 0

/-- When `rayDecompMinimizerSet C X B₀` is nonempty, `rayDecompMinimizer C X B₀` belongs to it. -/
theorem rayDecompMinimizer_mem_of_nonempty {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} {X B₀ : Matrix.SymmFrobenius ι}
    (h : (rayDecompMinimizerSet C X B₀).Nonempty) :
    rayDecompMinimizer C X B₀ ∈ rayDecompMinimizerSet C X B₀ := by
  classical
  dsimp only [rayDecompMinimizer]
  split_ifs
  exact h.some_mem

/-- For `IsSpectrahedralCone C` and nonzero `X ∈ C`, `rayDecompMinimizer C X B₀` belongs to
`rayDecompMinimizerSet C X B₀`. -/
theorem rayDecompMinimizer_mem {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {X : Matrix.SymmFrobenius ι} (hXC : X ∈ C) (hX0 : X ≠ 0) (B₀ : Matrix.SymmFrobenius ι) :
    rayDecompMinimizer C X B₀ ∈ rayDecompMinimizerSet C X B₀ :=
  rayDecompMinimizer_mem_of_nonempty (nonempty_rayDecompMinimizerSet hC hXC hX0 B₀)

/-- When `rayDecompMinimizerSet C X B₀ = {M}`, `rayDecompMinimizer C X B₀` equals `M`. -/
theorem rayDecompMinimizer_eq_of_singleton {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} {X B₀ M : Matrix.SymmFrobenius ι}
    (h : rayDecompMinimizerSet C X B₀ = {M}) :
    rayDecompMinimizer C X B₀ = M := by
  have hmem := rayDecompMinimizer_mem_of_nonempty (h.symm ▸ Set.singleton_nonempty M)
  rwa [h, Set.mem_singleton_iff] at hmem

/-- Step size `t_k = sup {t ≥ 0 | X - t • M ∈ C.minFace X}` along direction `M` from `X` in `C`. -/
noncomputable def rayDecompStepSize {ι : Type*}
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι))
    (X M : Matrix.SymmFrobenius ι) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ X - t • M ∈ C.minFace X}

/-- Definitional formula for `rayDecompStepSize`. -/
lemma rayDecompStepSize_def {ι : Type*}
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι)) (X M : Matrix.SymmFrobenius ι) :
    rayDecompStepSize C X M = sSup {t : ℝ | 0 ≤ t ∧ X - t • M ∈ C.minFace X} := rfl

/-- Since `C.minFace X` is a face of `C`, for `X ∈ C` and `M ∈ C`, `X - t • M ∈ C.minFace X` is
equivalent to `X - t • M ∈ C` for every `t ≥ 0`. -/
theorem rayDecompStepSet_eq_cone {ι : Type*}
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} {X M : Matrix.SymmFrobenius ι}
    (hXC : X ∈ C) (hMC : M ∈ C) :
    {t : ℝ | 0 ≤ t ∧ X - t • M ∈ C.minFace X} = {t : ℝ | 0 ≤ t ∧ X - t • M ∈ C} := by
  ext t
  refine and_congr_right fun ht ↦ ⟨PointedCone.mem_of_mem_minFace, fun hsub ↦ ?_⟩
  exact (C.isFaceOf_minFace X).mem_of_add_mem_left hsub (C.smul_mem ht hMC)
    (by rw [sub_add_cancel]; exact PointedCone.mem_minFace hXC)

/-- Exact interval characterization `[0, t_k]` and bounds `0 < t_k ≤ tr(X)` of the feasible step
sizes along `M ∈ traceOneSlice (C.minFace X)`. -/
theorem rayDecompStepSet_eq_Icc_and_pos {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {X M : Matrix.SymmFrobenius ι} (hXC : X ∈ C)
    (hM : M ∈ traceOneSlice (C.minFace X : PointedCone ℝ (Matrix.SymmFrobenius ι))) :
    {t : ℝ | 0 ≤ t ∧ X - t • M ∈ C.minFace X} = Set.Icc 0 (rayDecompStepSize C X M) ∧
      0 < rayDecompStepSize C X M ∧
      rayDecompStepSize C X M ≤ X.toMatrix.trace ∧
      X - rayDecompStepSize C X M • M ∈ C.minFace X := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ X - t • M ∈ C.minFace X}
  have hMC : M ∈ C := PointedCone.mem_of_mem_minFace hM.1
  have hS_eq : S = {t : ℝ | 0 ≤ t ∧ X - t • M ∈ C} := rayDecompStepSet_eq_cone hXC hMC
  have htr_ub : ∀ t ∈ S, t ≤ X.toMatrix.trace := fun t ht ↦ by
    rw [hS_eq] at ht
    have htr_nn : 0 ≤ (X - t • M).toMatrix.trace := (hC.le_psdCone ht.2).trace_nonneg
    rw [map_sub, map_smul, Matrix.trace_sub, Matrix.trace_smul, hM.2, smul_eq_mul, mul_one,
      sub_nonneg] at htr_nn
    exact htr_nn
  have hbdd : BddAbove S := ⟨X.toMatrix.trace, htr_ub⟩
  have h0_mem : (0 : ℝ) ∈ S :=
    ⟨le_rfl, by rw [zero_smul, sub_zero]; exact PointedCone.mem_minFace hXC⟩
  have hrange : LinearMap.range M.toMatrix.mulVecLin ≤ LinearMap.range X.toMatrix.mulVecLin :=
    ((mem_minFace_spectrahedral_iff_range_le hC hXC).mp hM.1).2
  have hX_psd : X.toMatrix.PosSemidef := hC.le_psdCone hXC
  have hM_psd : M.toMatrix.PosSemidef := hC.le_psdCone hMC
  have hC_closed : IsClosed (C : Set (Matrix.SymmFrobenius ι)) := hC.isClosed
  obtain ⟨L, hCL⟩ := hC
  have hXL : X ∈ L := by rw [hCL] at hXC; exact hXC.1
  have hML : M ∈ L := by rw [hCL] at hMC; exact hMC.1
  obtain ⟨ε, hε, hpsd_ε⟩ := (hX_psd.range_le_iff_exists_pos_sub_posSemidef hM_psd).mp hrange
  have hε_mem : ε ∈ S := by
    rw [hS_eq, hCL, Set.mem_ofPred_eq, mem_spectrahedralCone_iff, map_sub, map_smul]
    exact ⟨hε.le, L.sub_mem hXL (L.smul_mem ε hML), hpsd_ε⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Ici.inter
      (hC_closed.preimage (continuous_const.sub (continuous_id.smul continuous_const)))
  have hsup_mem : rayDecompStepSize C X M ∈ S := hS_closed.csSup_mem ⟨0, h0_mem⟩ hbdd
  have hpos : 0 < rayDecompStepSize C X M := lt_of_lt_of_le hε (le_csSup hbdd hε_mem)
  have hle_tr : rayDecompStepSize C X M ≤ X.toMatrix.trace := csSup_le ⟨0, h0_mem⟩ htr_ub
  have hIcc : S = Set.Icc 0 (rayDecompStepSize C X M) := by
    ext t
    refine ⟨fun ht ↦ ⟨ht.1, le_csSup hbdd ht⟩, fun ⟨ht0, htle⟩ ↦ ?_⟩
    rw [hS_eq] at hsup_mem ⊢
    refine ⟨ht0, ?_⟩
    let θ : ℝ := t / rayDecompStepSize C X M
    have hθ0 : 0 ≤ θ := div_nonneg ht0 hpos.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hpos).mpr htle)
    have hcomb : X - t • M = (1 - θ) • X + θ • (X - rayDecompStepSize C X M • M) := by
      have hmul : θ * rayDecompStepSize C X M = t := div_mul_cancel₀ t hpos.ne'
      rw [smul_sub, sub_smul, one_smul, smul_smul, hmul]; abel
    rw [hcomb]
    exact C.add_mem (C.smul_mem hθ1 hXC) (C.smul_mem hθ0 hsup_mem.2)
  exact ⟨hIcc, hpos, hle_tr, hsup_mem.2⟩

/-- Strict rank decrease and strict minimal-face dimension drop after a maximal step `t_k` along
any `M ∈ traceOneSlice (C.minFace X)`. -/
theorem rank_and_minFace_finrank_lt_rayDecompStep {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {X M : Matrix.SymmFrobenius ι} (hXC : X ∈ C)
    (hM : M ∈ traceOneSlice (C.minFace X : PointedCone ℝ (Matrix.SymmFrobenius ι))) :
    let X' := X - rayDecompStepSize C X M • M
    X' ∈ C.minFace X ∧
      X'.toMatrix.rank < X.toMatrix.rank ∧
      Module.finrank ℝ
          (Submodule.span ℝ
            ((C.minFace X' : PointedCone ℝ (Matrix.SymmFrobenius ι)) :
              Set (Matrix.SymmFrobenius ι))) <
        Module.finrank ℝ
          (Submodule.span ℝ
            ((C.minFace X : PointedCone ℝ (Matrix.SymmFrobenius ι)) :
              Set (Matrix.SymmFrobenius ι))) := by
  dsimp only
  let tk := rayDecompStepSize C X M
  let X' := X - tk • M
  obtain ⟨hIcc, htk_pos, _, hX'_mem⟩ := rayDecompStepSet_eq_Icc_and_pos hC hXC hM
  have hX'C : X' ∈ C := PointedCone.mem_of_mem_minFace hX'_mem
  have hMC : M ∈ C := PointedCone.mem_of_mem_minFace hM.1
  have hX'_psd : X'.toMatrix.PosSemidef := hC.le_psdCone hX'C
  have hM_psd : M.toMatrix.PosSemidef := hC.le_psdCone hMC
  have htkM_psd : (tk • M).toMatrix.PosSemidef := hC.le_psdCone (C.smul_mem htk_pos.le hMC)
  have hsum_eq : X'.toMatrix + (tk • M).toMatrix = X.toMatrix := by rw [← map_add, sub_add_cancel]
  have hrank_le : X'.toMatrix.rank ≤ X.toMatrix.rank :=
    hsum_eq ▸ hX'_psd.rank_le_rank_add_left htkM_psd
  have hnot_range :
      ¬ LinearMap.range M.toMatrix.mulVecLin ≤ LinearMap.range X'.toMatrix.mulVecLin := by
    intro hrange
    obtain ⟨L, hCL⟩ := hC
    have hX'L : X' ∈ L := by rw [hCL] at hX'C; exact hX'C.1
    have hML : M ∈ L := by rw [hCL] at hMC; exact hMC.1
    obtain ⟨δ, hδ, hpsd_δ⟩ := (hX'_psd.range_le_iff_exists_pos_sub_posSemidef hM_psd).mp hrange
    have hmem_more : tk + δ ∈ {t : ℝ | 0 ≤ t ∧ X - t • M ∈ C.minFace X} := by
      rw [rayDecompStepSet_eq_cone hXC hMC, hCL, Set.mem_ofPred_eq, mem_spectrahedralCone_iff]
      have heq : X - (tk + δ) • M = X' - δ • M := by dsimp only [X']; rw [add_smul, sub_sub]
      rw [heq, map_sub, map_smul]
      exact ⟨by linarith, L.sub_mem hX'L (L.smul_mem δ hML), hpsd_δ⟩
    rw [hIcc] at hmem_more
    linarith [hmem_more.2]
  have hrank_lt : X'.toMatrix.rank < X.toMatrix.rank := by
    refine lt_of_le_of_ne hrank_le fun hr_eq ↦ hnot_range ?_
    have hrange_tkM := hX'_psd.range_le_of_rank_add_le htkM_psd (by rw [hsum_eq, hr_eq])
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hrange_tkM ⟨tk⁻¹ • v, rfl⟩
    refine ⟨w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hw
    rw [Matrix.mulVecLin_apply, hw, map_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_inv_smul₀ htk_pos.ne']
    rfl
  let S' : Set (Matrix.SymmFrobenius ι) := (C.minFace X' : PointedCone ℝ (Matrix.SymmFrobenius ι))
  let S0 : Set (Matrix.SymmFrobenius ι) := (C.minFace X : PointedCone ℝ (Matrix.SymmFrobenius ι))
  have hspan_le : Submodule.span ℝ S' ≤ Submodule.span ℝ S0 :=
    Submodule.span_mono (PointedCone.minFace_mono_of_mem hX'_mem)
  have hM_not_span : M ∉ Submodule.span ℝ S' := fun hM_span ↦
    hnot_range <| Submodule.span_induction
      (p := fun Z _ ↦ LinearMap.range Z.toMatrix.mulVecLin ≤ LinearMap.range X'.toMatrix.mulVecLin)
      (fun Z hZ ↦ ((mem_minFace_spectrahedral_iff_range_le hC hX'C).mp hZ).2)
      (by rintro _ ⟨v, rfl⟩; rw [map_zero, Matrix.mulVecLin_apply, Matrix.zero_mulVec]
          exact Submodule.zero_mem _)
      (fun Z₁ Z₂ _ _ h₁ h₂ ↦ by
        rintro _ ⟨v, rfl⟩; rw [map_add, Matrix.mulVecLin_apply, Matrix.add_mulVec]
        exact Submodule.add_mem _ (h₁ ⟨v, rfl⟩) (h₂ ⟨v, rfl⟩))
      (fun c Z _ hZ ↦ by
        rintro _ ⟨v, rfl⟩; rw [map_smul, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ c (hZ ⟨v, rfl⟩)) hM_span
  exact ⟨hX'_mem, hrank_lt, Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne hspan_le fun heq ↦ hM_not_span (heq ▸ Submodule.subset_span hM.1))⟩

/-- Largest eigenvalue `sup_i λ_i(A)` of a real Hermitian matrix `A` on a nonempty finite index
type `κ` (`0` if `κ` is empty). -/
noncomputable def maxEigenvalue {κ : Type*} [Fintype κ]
    (A : Matrix κ κ ℝ) (hA : A.IsHermitian) : ℝ := by
  classical
  exact if h : Nonempty κ then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) hA.eigenvalues
  else 0

/-- Closed-form step-size formula under facial reduction: when `Q` has orthonormal columns
(`Qᵀ * Q = 1`), `X = Q X̃ Qᵀ` with `X̃` positive definite, and `M = Q M̃ Qᵀ` with
`M̃ ∈ traceOneSlice (psdCone (Fin r))`, the step size `rayDecompStepSize C X M` equals the
reciprocal of the maximum eigenvalue of `X̃^{-1/2} M̃ X̃^{-1/2}`. -/
theorem rayDecompStepSize_eq_inv_maxEigenvalue {ι : Type*} [Fintype ι] {r : ℕ}
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {Q : Matrix ι (Fin r) ℝ} (hQ : Qᵀ * Q = 1)
    {Xtilde Mtilde : Matrix.SymmFrobenius (Fin r)}
    (hXtilde : Xtilde.toMatrix.PosDef)
    (hMtilde : Mtilde ∈ traceOneSlice (ProperCone.psdCone (Fin r)).toPointedCone)
    (hXC : congSymm Q Xtilde ∈ C)
    (hMC : congSymm Q Mtilde ∈ C) :
    open scoped MatrixOrder in
    let Ssqrt := CFC.sqrt Xtilde.toMatrix
    let A := Ssqrt⁻¹ * Mtilde.toMatrix * Ssqrt⁻¹
    ∃ hA : A.IsHermitian,
      0 < maxEigenvalue A hA ∧
      {t : ℝ |
          0 ≤ t ∧ congSymm Q Xtilde - t • congSymm Q Mtilde ∈ C.minFace (congSymm Q Xtilde)} =
        {t : ℝ | 0 ≤ t ∧ (Xtilde - t • Mtilde).toMatrix.PosSemidef} ∧
      rayDecompStepSize C (congSymm Q Xtilde) (congSymm Q Mtilde) =
        (maxEigenvalue A hA)⁻¹ := by
  classical
  open scoped MatrixOrder in
  let X := congSymm Q Xtilde
  let M := congSymm Q Mtilde
  have hQ_inj : Function.Injective Q.mulVecLin := fun u₁ u₂ hu ↦ by
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] using
      congrArg Qᵀ.mulVec hu
  have hr_pos : Nonempty (Fin r) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have htr := hMtilde.2; have h0 : Mtilde.toMatrix.trace = 0 := by simp [Matrix.trace]
    linarith
  obtain ⟨L, hCL⟩ := hC
  have hXL : X ∈ L := by rw [hCL] at hXC; exact hXC.1
  have hML : M ∈ L := by rw [hCL] at hMC; exact hMC.1
  have hset_eq : {t : ℝ | 0 ≤ t ∧ X - t • M ∈ C.minFace X} =
      {t : ℝ | 0 ≤ t ∧ (Xtilde - t • Mtilde).toMatrix.PosSemidef} := by
    rw [rayDecompStepSet_eq_cone hXC hMC]; ext t
    refine and_congr_right fun _ ↦ ?_
    have hsub_cong : X - t • M = congSymm Q (Xtilde - t • Mtilde) := by
      dsimp only [X, M]; rw [map_sub, map_smul]
    rw [hCL, mem_spectrahedralCone_iff]
    exact ⟨fun ⟨_, hpsd⟩ ↦ mem_psdCone_of_congSymm_mem_psdCone hQ_inj (hsub_cong ▸ hpsd),
      fun hpsd ↦ ⟨L.sub_mem hXL (L.smul_mem t hML), hsub_cong ▸ congSymm_mem_psdCone Q hpsd⟩⟩
  let Ssqrt := CFC.sqrt Xtilde.toMatrix
  have hS_psd : Ssqrt.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Xtilde.toMatrix)
  have hSS : Ssqrt * Ssqrt = Xtilde.toMatrix :=
    CFC.sqrt_mul_sqrt_self Xtilde.toMatrix hXtilde.posSemidef.nonneg
  have hS_symm : Ssqrtᵀ = Ssqrt := Matrix.isHermitian_iff_isSymm.mp hS_psd.isHermitian
  have hS_unit : IsUnit Ssqrt.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hdet := congrArg Matrix.det hSS
    rw [Matrix.det_mul, h0, zero_mul] at hdet; exact hXtilde.det_pos.ne hdet
  have hS_mul_inv : Ssqrt * Ssqrt⁻¹ = 1 := Matrix.mul_nonsing_inv Ssqrt hS_unit
  have hS_inv_mul : Ssqrt⁻¹ * Ssqrt = 1 := Matrix.nonsing_inv_mul Ssqrt hS_unit
  have hSinv_symm : (Ssqrt⁻¹)ᵀ = Ssqrt⁻¹ := by rw [Matrix.transpose_nonsing_inv Ssqrt, hS_symm]
  let A : Matrix (Fin r) (Fin r) ℝ := Ssqrt⁻¹ * Mtilde.toMatrix * Ssqrt⁻¹
  have hA_herm : A.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change (Ssqrt⁻¹ * Mtilde.toMatrix * Ssqrt⁻¹)ᵀ = Ssqrt⁻¹ * Mtilde.toMatrix * Ssqrt⁻¹
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hSinv_symm, Mtilde.transpose_toMatrix,
      Matrix.mul_assoc]
  have hA_psd : A.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA_herm fun x ↦ ?_
    rw [star_trivial, show A = Ssqrt⁻¹ * (Mtilde.toMatrix * Ssqrt⁻¹) from Matrix.mul_assoc _ _ _,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hSinv_symm]
    simpa only [star_trivial] using
      (hMtilde.1 : Mtilde.toMatrix.PosSemidef).dotProduct_mulVec_nonneg (Ssqrt⁻¹.mulVec x)
  have hA_ne : A ≠ 0 := fun hA0 ↦ by
    have hM0 : Mtilde.toMatrix = 0 := by
      calc Mtilde.toMatrix = (Ssqrt * Ssqrt⁻¹) * Mtilde.toMatrix * (Ssqrt⁻¹ * Ssqrt) := by
              rw [hS_mul_inv, hS_inv_mul, Matrix.one_mul, Matrix.mul_one]
        _ = Ssqrt * A * Ssqrt := by simp only [A, Matrix.mul_assoc]
        _ = 0 := by rw [hA0, Matrix.mul_zero, Matrix.zero_mul]
    have htr := hMtilde.2; rw [hM0, Matrix.trace_zero] at htr; exact zero_ne_one htr
  let lam_max := maxEigenvalue A hA_herm
  have hlam_eq : lam_max =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hr_pos) hA_herm.eigenvalues := by
    change (if h : Nonempty (Fin r) then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) hA_herm.eigenvalues else 0) = _
    split_ifs; rfl
  have hlam_pos : 0 < lam_max := by
    by_contra hle; push Not at hle; apply hA_ne
    rw [← hA_herm.eigenvalues_eq_zero_iff]; ext i
    have hi_le : hA_herm.eigenvalues i ≤ lam_max := by
      rw [hlam_eq]; exact Finset.le_sup' hA_herm.eigenvalues (Finset.mem_univ i)
    exact le_antisymm (hi_le.trans hle) (hA_psd.eigenvalues_nonneg i)
  have hpsd_iff : ∀ t : ℝ, 0 ≤ t →
      ((Xtilde - t • Mtilde).toMatrix.PosSemidef ↔ t ≤ lam_max⁻¹) := by
    intro t ht
    have hherm1 : ((1 : Matrix (Fin r) (Fin r) ℝ) - t • A).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      change ((1 : Matrix (Fin r) (Fin r) ℝ) - t • A)ᵀ = _
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.isHermitian_iff_isSymm.mp hA_herm]
    have hcong_iff : (Xtilde - t • Mtilde).toMatrix.PosSemidef ↔
        ((1 : Matrix (Fin r) (Fin r) ℝ) - t • A).PosSemidef := by
      constructor
      · intro hpsd
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm1 fun x ↦ ?_
        have hid : (1 : Matrix (Fin r) (Fin r) ℝ) - t • A =
            Ssqrt⁻¹ * (Xtilde - t • Mtilde).toMatrix * Ssqrt⁻¹ := by
          rw [map_sub, map_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
          have h1 : Ssqrt⁻¹ * Xtilde.toMatrix * Ssqrt⁻¹ = 1 := by
            calc Ssqrt⁻¹ * Xtilde.toMatrix * Ssqrt⁻¹
                = (Ssqrt⁻¹ * Ssqrt) * (Ssqrt * Ssqrt⁻¹) := by
                    rw [← hSS]; simp only [Matrix.mul_assoc]
              _ = 1 := by rw [hS_inv_mul, hS_mul_inv, Matrix.one_mul]
          rw [h1]
        rw [star_trivial, hid, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSinv_symm]
        simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (Ssqrt⁻¹.mulVec x)
      · intro hpsd
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (Xtilde - t • Mtilde).isHermitian_toMatrix fun x ↦ ?_
        have hid : (Xtilde - t • Mtilde).toMatrix =
            Ssqrt * ((1 : Matrix (Fin r) (Fin r) ℝ) - t • A) * Ssqrt := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSS, Matrix.mul_smul,
            Matrix.smul_mul, map_sub, map_smul]
          have h2 : Ssqrt * A * Ssqrt = Mtilde.toMatrix := by
            calc Ssqrt * (Ssqrt⁻¹ * Mtilde.toMatrix * Ssqrt⁻¹) * Ssqrt
                = (Ssqrt * Ssqrt⁻¹) * Mtilde.toMatrix * (Ssqrt⁻¹ * Ssqrt) := by
                    simp only [Matrix.mul_assoc]
              _ = Mtilde.toMatrix := by rw [hS_mul_inv, hS_inv_mul, Matrix.one_mul, Matrix.mul_one]
          rw [h2]
        rw [star_trivial, hid, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm]
        simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (Ssqrt.mulVec x)
    rw [hcong_iff]
    constructor
    · intro hpsd
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact inv_nonneg.mpr hlam_pos.le
      · rw [le_inv_comm₀ ht_pos hlam_pos, hlam_eq]
        refine Finset.sup'_le (Finset.univ_nonempty_iff.mpr hr_pos) _ fun i _ ↦ ?_
        let bi := hA_herm.eigenvectorBasis i
        have hbi := hpsd.dotProduct_mulVec_nonneg bi.ofLp
        rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          hA_herm.mulVec_eigenvectorBasis, dotProduct_sub, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul] at hbi
        have hnorm1 : dotProduct bi.ofLp bi.ofLp = 1 := by
          have h := hA_herm.eigenvectorBasis.orthonormal.1 i
          have hsq : ‖bi‖ ^ 2 = 1 := by rw [h, one_pow]
          rw [EuclideanSpace.norm_sq_eq] at hsq
          simp only [Real.norm_eq_abs, sq_abs] at hsq
          simpa only [dotProduct, sq] using hsq
        rw [hnorm1, mul_one, sub_nonneg] at hbi
        calc hA_herm.eigenvalues i
            = t⁻¹ * (t * hA_herm.eigenvalues i) := by
                rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
          _ ≤ t⁻¹ * 1 := mul_le_mul_of_nonneg_left hbi (inv_nonneg.mpr ht_pos.le)
          _ = t⁻¹ := mul_one _
    · intro htle
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm1 fun x ↦ ?_
      obtain ⟨hAx, hxx⟩ := quadForm_eq_sum_eigenvalues hA_herm x
      rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg, hAx, hxx, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_le : hA_herm.eigenvalues i ≤ lam_max := by
        rw [hlam_eq]; exact Finset.le_sup' hA_herm.eigenvalues (Finset.mem_univ i)
      have hprod_le : t * hA_herm.eigenvalues i ≤ 1 :=
        (mul_le_mul_of_nonneg_left hi_le ht).trans
          ((mul_le_mul_of_nonneg_right htle hlam_pos.le).trans_eq (inv_mul_cancel₀ hlam_pos.ne'))
      calc t * (hA_herm.eigenvalues i * (dotProduct (hA_herm.eigenvectorBasis i).ofLp x) ^ 2)
          = (t * hA_herm.eigenvalues i) *
              (dotProduct (hA_herm.eigenvectorBasis i).ofLp x) ^ 2 := by ring
        _ ≤ 1 * (dotProduct (hA_herm.eigenvectorBasis i).ofLp x) ^ 2 :=
            mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
        _ = (dotProduct (hA_herm.eigenvectorBasis i).ofLp x) ^ 2 := one_mul _
  have hset_Icc : {t : ℝ | 0 ≤ t ∧ X - t • M ∈ C.minFace X} = Set.Icc 0 lam_max⁻¹ := by
    rw [hset_eq]; ext t
    exact ⟨fun ⟨ht0, hpsd⟩ ↦ ⟨ht0, (hpsd_iff t ht0).mp hpsd⟩,
      fun ⟨ht0, htle⟩ ↦ ⟨ht0, (hpsd_iff t ht0).mpr htle⟩⟩
  refine ⟨hA_herm, hlam_pos, hset_eq, ?_⟩
  rw [rayDecompStepSize_def]
  change sSup {t : ℝ | 0 ≤ t ∧ X - t • M ∈ C.minFace X} = lam_max⁻¹
  rw [hset_Icc, csSup_Icc (inv_nonneg.mpr hlam_pos.le)]

/-- Sequence of residual iterates `X_k` produced by iterative extreme-ray subtraction from initial
matrix `X` using probe sequence `B : ℕ → Matrix.SymmFrobenius ι` (0-indexed:
`rayDecompState C X B 0 = X`). -/
noncomputable def rayDecompState {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι))
    (X : Matrix.SymmFrobenius ι) (B : ℕ → Matrix.SymmFrobenius ι) :
    ℕ → Matrix.SymmFrobenius ι
  | 0 => X
  | k + 1 => by
    classical
    let Xk := rayDecompState C X B k
    exact if Xk = 0 then 0
    else
      let Mk := rayDecompMinimizer C Xk (B k)
      Xk - rayDecompStepSize C Xk Mk • Mk

@[simp, grind =]
lemma rayDecompState_zero {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι))
    (X : Matrix.SymmFrobenius ι) (B : ℕ → Matrix.SymmFrobenius ι) :
    rayDecompState C X B 0 = X := rfl

/-- Step-`k` ray generator `M_k` selected from `traceOneSlice (C.minFace X_k)` (`0` once
`rayDecompState C X B k = 0`). -/
noncomputable def rayDecompRay {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι))
    (X : Matrix.SymmFrobenius ι) (B : ℕ → Matrix.SymmFrobenius ι) (k : ℕ) :
    Matrix.SymmFrobenius ι := by
  classical
  let Xk := rayDecompState C X B k
  exact if Xk = 0 then 0 else rayDecompMinimizer C Xk (B k)

/-- Active-step formula for `rayDecompRay` when `rayDecompState C X B k ≠ 0`. -/
theorem rayDecompRay_of_ne_zero {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} {X : Matrix.SymmFrobenius ι}
    {B : ℕ → Matrix.SymmFrobenius ι} {k : ℕ} (hk : rayDecompState C X B k ≠ 0) :
    rayDecompRay C X B k = rayDecompMinimizer C (rayDecompState C X B k) (B k) := by
  classical
  change (if rayDecompState C X B k = 0 then 0 else _) = _
  split_ifs with h0
  · exact False.elim (hk h0)
  · rfl

/-- Step-`k` weight `t_k` along `rayDecompRay C X B k` (`0` once `rayDecompState C X B k = 0`). -/
noncomputable def rayDecompWeight {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι))
    (X : Matrix.SymmFrobenius ι) (B : ℕ → Matrix.SymmFrobenius ι) (k : ℕ) : ℝ := by
  classical
  let Xk := rayDecompState C X B k
  exact if Xk = 0 then 0 else rayDecompStepSize C Xk (rayDecompMinimizer C Xk (B k))

/-- Active-step formula for `rayDecompWeight` when `rayDecompState C X B k ≠ 0`. -/
theorem rayDecompWeight_of_ne_zero {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} {X : Matrix.SymmFrobenius ι}
    {B : ℕ → Matrix.SymmFrobenius ι} {k : ℕ} (hk : rayDecompState C X B k ≠ 0) :
    rayDecompWeight C X B k =
      rayDecompStepSize C (rayDecompState C X B k)
        (rayDecompMinimizer C (rayDecompState C X B k) (B k)) := by
  classical
  change (if rayDecompState C X B k = 0 then 0 else _) = _
  split_ifs with h0
  · exact False.elim (hk h0)
  · rfl

/-- One-step recurrence `X_{k+1} = X_k - t_k • M_k` valid at every index `k : ℕ`. -/
theorem rayDecompState_succ {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι))
    (X : Matrix.SymmFrobenius ι) (B : ℕ → Matrix.SymmFrobenius ι) (k : ℕ) :
    rayDecompState C X B (k + 1) =
      rayDecompState C X B k - rayDecompWeight C X B k • rayDecompRay C X B k := by
  classical
  change (if rayDecompState C X B k = 0 then 0 else _) =
    rayDecompState C X B k - (if rayDecompState C X B k = 0 then 0 else _) •
      (if rayDecompState C X B k = 0 then 0 else _)
  split_ifs with h0
  · rw [h0, zero_smul, sub_zero]
  · rfl

/-- Once `rayDecompState C X B k = 0`, all subsequent states remain `0`. -/
theorem rayDecompState_eq_zero_of_le {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} {X : Matrix.SymmFrobenius ι}
    {B : ℕ → Matrix.SymmFrobenius ι} {k m : ℕ}
    (hk : rayDecompState C X B k = 0) (hkm : k ≤ m) :
    rayDecompState C X B m = 0 := by
  classical
  induction hkm with
  | refl => exact hk
  | @step j _ ih =>
    change (if rayDecompState C X B j = 0 then 0 else _) = 0
    rw [ih]; simp

/-- Every iterate `rayDecompState C X B k` belongs to `C` whenever `IsSpectrahedralCone C` and
`X ∈ C`. -/
theorem rayDecompState_mem {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {X : Matrix.SymmFrobenius ι} (hXC : X ∈ C) (B : ℕ → Matrix.SymmFrobenius ι) :
    ∀ k : ℕ, rayDecompState C X B k ∈ C
  | 0 => hXC
  | k + 1 => by
    classical
    let Xk := rayDecompState C X B k
    have hXk : Xk ∈ C := rayDecompState_mem hC hXC B k
    change (if Xk = 0 then 0 else _) ∈ C
    split_ifs with h0
    · exact C.zero_mem
    · exact PointedCone.mem_of_mem_minFace
        (rayDecompStepSet_eq_Icc_and_pos hC hXk (rayDecompMinimizer_mem hC hXk h0 (B k)).1).2.2.2

/-- At every active step (`X_k ≠ 0`), the rank strictly decreases:
`(X_{k+1}).toMatrix.rank < (X_k).toMatrix.rank`. -/
theorem rank_rayDecompState_succ_lt {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {X : Matrix.SymmFrobenius ι} (hXC : X ∈ C) (B : ℕ → Matrix.SymmFrobenius ι)
    {k : ℕ} (hk : rayDecompState C X B k ≠ 0) :
    (rayDecompState C X B (k + 1)).toMatrix.rank < (rayDecompState C X B k).toMatrix.rank := by
  let Xk := rayDecompState C X B k
  have hXk : Xk ∈ C := rayDecompState_mem hC hXC B k
  have hMk := (rayDecompMinimizer_mem hC hXk hk (B k)).1
  have hlt := (rank_and_minFace_finrank_lt_rayDecompStep hC hXk hMk).2.1
  rwa [rayDecompState_succ, rayDecompWeight_of_ne_zero hk, rayDecompRay_of_ne_zero hk]

/-- Deterministic finite termination in at most `X.toMatrix.rank ≤ Fintype.card ι` iterations for
every probe sequence `B`. -/
theorem rayDecompState_eq_zero_at_rank {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {X : Matrix.SymmFrobenius ι} (hXC : X ∈ C) (B : ℕ → Matrix.SymmFrobenius ι) :
    rayDecompState C X B X.toMatrix.rank = 0 ∧ X.toMatrix.rank ≤ Fintype.card ι := by
  have hrank_card : X.toMatrix.rank ≤ Fintype.card ι := by
    change Module.finrank ℝ (LinearMap.range X.toMatrix.mulVecLin) ≤ Fintype.card ι
    simpa only [Module.finrank_fintype_fun_eq_card] using
      Submodule.finrank_le (LinearMap.range X.toMatrix.mulVecLin)
  refine ⟨?_, hrank_card⟩
  have hbound : ∀ k : ℕ, rayDecompState C X B k = 0 ∨
      (rayDecompState C X B k).toMatrix.rank + k ≤ X.toMatrix.rank := fun k ↦ by
    induction k with
    | zero => exact Or.inr (Nat.add_zero _ ▸ le_rfl)
    | succ k ih =>
      rcases ih with hk0 | hkle
      · exact Or.inl (rayDecompState_eq_zero_of_le hk0 (Nat.le_succ k))
      · by_cases hk1 : rayDecompState C X B (k + 1) = 0
        · exact Or.inl hk1
        · have hk_ne : rayDecompState C X B k ≠ 0 :=
            fun h0 ↦ hk1 (rayDecompState_eq_zero_of_le h0 (Nat.le_succ k))
          have hlt := rank_rayDecompState_succ_lt hC hXC B hk_ne
          exact Or.inr (by omega)
  rcases hbound X.toMatrix.rank with h0 | hle
  · exact h0
  · have hr0 : (rayDecompState C X B X.toMatrix.rank).toMatrix.rank = 0 := by omega
    have hrange0 : LinearMap.range (rayDecompState C X B X.toMatrix.rank).toMatrix.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    apply Matrix.SymmFrobenius.toMatrix_eq_zero_iff.mp
    ext i j
    classical
    have hcol : (rayDecompState C X B X.toMatrix.rank).toMatrix.mulVec (Pi.single j 1) = 0 :=
      (Submodule.mem_bot ℝ).mp (hrange0 ▸ ⟨Pi.single j 1, rfl⟩)
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply] using
      congrFun hcol i

/-- Minimal iteration index `r` at which `rayDecompState C X B r = 0` (`0` if never zero). -/
noncomputable def rayDecompLength {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι))
    (X : Matrix.SymmFrobenius ι) (B : ℕ → Matrix.SymmFrobenius ι) : ℕ := by
  classical
  exact if h : ∃ r, rayDecompState C X B r = 0 then Nat.find h else 0

/-- Characterization of `rayDecompLength C X B` for `X ∈ C`: `X_r = 0`, `r ≤ rank(X) ≤ |ι|`, and
`X_k ≠ 0` for all `k < r`. -/
theorem rayDecompLength_spec {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {X : Matrix.SymmFrobenius ι} (hXC : X ∈ C) (B : ℕ → Matrix.SymmFrobenius ι) :
    rayDecompState C X B (rayDecompLength C X B) = 0 ∧
      rayDecompLength C X B ≤ X.toMatrix.rank ∧
      X.toMatrix.rank ≤ Fintype.card ι ∧
      ∀ k < rayDecompLength C X B, rayDecompState C X B k ≠ 0 := by
  classical
  obtain ⟨h0_rank, hrank_card⟩ := rayDecompState_eq_zero_at_rank hC hXC B
  have hex : ∃ r, rayDecompState C X B r = 0 := ⟨X.toMatrix.rank, h0_rank⟩
  have hlen_eq : rayDecompLength C X B = Nat.find hex := by
    change (if h : ∃ r, rayDecompState C X B r = 0 then Nat.find h else 0) = Nat.find hex
    split_ifs; rfl
  rw [hlen_eq]
  exact ⟨Nat.find_spec hex, Nat.find_min' hex h0_rank, hrank_card, fun k hk ↦ Nat.find_min hex hk⟩

/-- For any spectrahedral cone `C` and nonzero `X ∈ C`, at least one decomposition step is taken:
`1 ≤ rayDecompLength C X B`. -/
theorem rayDecompLength_pos_of_ne_zero {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {X : Matrix.SymmFrobenius ι} (hXC : X ∈ C) (hX0 : X ≠ 0)
    (B : ℕ → Matrix.SymmFrobenius ι) :
    1 ≤ rayDecompLength C X B :=
  Nat.one_le_iff_ne_zero.mpr fun hr0 ↦ hX0 <| by
    have h0 := (rayDecompLength_spec hC hXC B).1
    rwa [hr0, rayDecompState_zero] at h0

/-- Deterministic telescoping decomposition `X = ∑_{k < r} t_k • M_k` with strictly positive
weights `0 < t_k` and unit-trace cone elements `M_k ∈ traceOneSlice (C.minFace X_k)`. -/
theorem eq_sum_rayDecomp_and_weight_pos {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {X : Matrix.SymmFrobenius ι} (hXC : X ∈ C) (B : ℕ → Matrix.SymmFrobenius ι) :
    X = ∑ k ∈ Finset.range (rayDecompLength C X B),
          rayDecompWeight C X B k • rayDecompRay C X B k ∧
      ∀ k < rayDecompLength C X B,
        0 < rayDecompWeight C X B k ∧
        rayDecompRay C X B k ∈
          traceOneSlice (C.minFace (rayDecompState C X B k) : PointedCone ℝ _) := by
  obtain ⟨h0_len, _, _, hne⟩ := rayDecompLength_spec hC hXC B
  have htel : ∀ m : ℕ, X = rayDecompState C X B m +
      ∑ k ∈ Finset.range m, rayDecompWeight C X B k • rayDecompRay C X B k := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      conv_lhs => rw [ih]
      rw [Finset.sum_range_succ, rayDecompState_succ]; abel_nf
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have h := htel (rayDecompLength C X B); rwa [h0_len, zero_add] at h
  · have hXk_ne : rayDecompState C X B k ≠ 0 := hne k hk
    have hXk_C : rayDecompState C X B k ∈ C := rayDecompState_mem hC hXC B k
    have hMk := (rayDecompMinimizer_mem hC hXk_C hXk_ne (B k)).1
    have hpos := (rayDecompStepSet_eq_Icc_and_pos hC hXk_C hMk).2.1
    rw [rayDecompWeight_of_ne_zero hXk_ne, rayDecompRay_of_ne_zero hXk_ne]
    exact ⟨hpos, hMk⟩

end RayDecompositionAlgorithm

/-! ### Probability-one correctness under continuous random probes -/

section ProbabilisticCorrectness

private lemma mem_traceOneSlice_minFace_iff {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {Y Z : Matrix.SymmFrobenius ι} (hY : Y ∈ C) :
    Z ∈ traceOneSlice (C.minFace Y : PointedCone ℝ (Matrix.SymmFrobenius ι)) ↔
      Z ∈ traceOneSlice C ∧ ∃ n : ℕ, Y - ((n : ℝ) + 1)⁻¹ • Z ∈ C := by
  refine ⟨fun hZ ↦ ⟨⟨PointedCone.mem_of_mem_minFace hZ.1, hZ.2⟩, ?_⟩,
    fun ⟨hZ, n, hn⟩ ↦ ⟨PointedCone.mem_minFace_of_sub_smul_mem hY hZ.1 (by positivity) hn, hZ.2⟩⟩
  obtain ⟨hIcc, hpos, _, _⟩ := rayDecompStepSet_eq_Icc_and_pos hC hY hZ
  obtain ⟨n, hn⟩ := exists_nat_gt (rayDecompStepSize C Y Z)⁻¹
  have hle : ((n : ℝ) + 1)⁻¹ ≤ rayDecompStepSize C Y Z := by
    rw [inv_le_comm₀ (by positivity) hpos]
    exact hn.le.trans (by exact_mod_cast Nat.le_succ n)
  have hmem : ((n : ℝ) + 1)⁻¹ ∈ {t : ℝ | 0 ≤ t ∧ Y - t • Z ∈ C.minFace Y} := by
    rw [hIcc]
    exact ⟨by positivity, hle⟩
  exact ⟨n, PointedCone.mem_of_mem_minFace hmem.2⟩

private lemma isClosed_exists_mem_of_isCompact {α F : Type*} [TopologicalSpace α]
    [TopologicalSpace F] {K : Set F} (hK : IsCompact K) {P : α → F → Prop}
    (hP : IsClosed {p : α × F | P p.1 p.2}) :
    IsClosed {a : α | ∃ z ∈ K, P a z} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set (α × K) := Prod.map id Subtype.val ⁻¹' {p : α × F | P p.1 p.2}
  have hS : IsClosed S := hP.preimage (continuous_id.prodMap continuous_subtype_val)
  have himg : Prod.fst '' S = {a : α | ∃ z ∈ K, P a z} := by
    ext a
    exact ⟨fun ⟨⟨a', z, hz⟩, hp, ha⟩ ↦ ha ▸ ⟨z, hz, hp⟩,
      fun ⟨z, hz, hp⟩ ↦ ⟨⟨a, z, hz⟩, hp, rfl⟩⟩
  rw [← himg]
  exact isClosedMap_fst_of_compactSpace S hS

private lemma isClosed_stepSub_and_inner_le {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C) (t b : ℝ) :
    IsClosed {p : (Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι) × Matrix.SymmFrobenius ι |
      p.1.1 - t • p.2 ∈ C ∧ inner ℝ p.1.2 p.2 ≤ b} := by
  let E := Matrix.SymmFrobenius ι
  have h1 : IsClosed {p : (E × E) × E | p.1.1 - t • p.2 ∈ C} :=
    hC.isClosed.preimage (f := fun p : (E × E) × E ↦ p.1.1 - t • p.2)
      (continuous_fst.fst.sub ((continuous_const (y := t)).smul continuous_snd))
  have h2 : IsClosed {p : (E × E) × E | inner ℝ p.1.2 p.2 ≤ b} :=
    isClosed_le (f := fun p : (E × E) × E ↦ inner ℝ p.1.2 p.2) (g := fun _ ↦ b)
      (continuous_fst.snd.inner continuous_snd) continuous_const
  exact h1.inter h2

private lemma tendsto_add_inv_nat_add_one (v : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ v + ((m : ℝ) + 1)⁻¹) Filter.atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_self_add_left, Real.norm_of_nonneg (by positivity), inv_lt_comm₀ (by positivity) hε]
  exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)

private noncomputable def rayDecompOptVal {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι))
    (p : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι) : ℝ := by
  classical
  exact if p.1 ∈ C ∧ p.1 ≠ 0 then
    sInf ((fun Z ↦ inner ℝ p.2 Z) ''
      traceOneSlice (C.minFace p.1 : PointedCone ℝ (Matrix.SymmFrobenius ι)))
  else 0

private lemma mem_rayDecompMinimizerSet_iff_le_optVal {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {Y c M : Matrix.SymmFrobenius ι} (hYC : Y ∈ C) (hY0 : Y ≠ 0) :
    M ∈ rayDecompMinimizerSet C Y c ↔
      M ∈ traceOneSlice (C.minFace Y : PointedCone ℝ (Matrix.SymmFrobenius ι)) ∧
        inner ℝ c M ≤ rayDecompOptVal C (Y, c) := by
  classical
  let F : PointedCone ℝ (Matrix.SymmFrobenius ι) := (C.minFace Y : PointedCone ℝ _)
  have hF_spec : IsSpectrahedralCone F := isSpectrahedralCone_of_isFaceOf hC (C.isFaceOf_minFace Y)
  have hKY_ne : (traceOneSlice F).Nonempty :=
    nonempty_traceOneSlice_of_ne_zero hF_spec.le_psdCone (PointedCone.mem_minFace hYC) hY0
  have hImg_comp : IsCompact ((fun Z ↦ inner ℝ c Z) '' traceOneSlice F) :=
    (isCompact_traceOneSlice hF_spec.le_psdCone hF_spec.isClosed).image
      (continuous_const.inner continuous_id)
  have hval : rayDecompOptVal C (Y, c) = sInf ((fun Z ↦ inner ℝ c Z) '' traceOneSlice F) := by
    change (if Y ∈ C ∧ Y ≠ 0 then _ else 0) = _
    split_ifs with h
    · rfl
    · exact False.elim (h ⟨hYC, hY0⟩)
  rw [mem_rayDecompMinimizerSet_iff, hval]
  refine and_congr_right fun _ ↦ ⟨fun hmin ↦ le_csInf (hKY_ne.image _) ?_, fun hle W hW ↦
    hle.trans (csInf_le hImg_comp.bddBelow ⟨W, hW, rfl⟩)⟩
  rintro _ ⟨W, hW, rfl⟩
  exact hmin W hW

private lemma measurableSet_activeDomain {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C) :
    MeasurableSet {p : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι | p.1 ∈ C ∧ p.1 ≠ 0} :=
  (hC.isClosed.preimage continuous_fst).measurableSet.inter
    (isClosed_singleton.preimage continuous_fst).measurableSet.compl

private lemma measurable_rayDecompOptVal {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C) :
    Measurable (rayDecompOptVal C) := by
  classical
  let E := Matrix.SymmFrobenius ι
  let Active : Set (E × E) := {p | p.1 ∈ C ∧ p.1 ≠ 0}
  have hAct_meas : MeasurableSet Active := measurableSet_activeDomain hC
  have hD₁_comp : IsCompact (traceOneSlice C) := isCompact_traceOneSlice hC.le_psdCone hC.isClosed
  refine measurable_of_Iio fun a ↦ ?_
  let Sub : ℕ → ℕ → Set (E × E) := fun m n ↦
    {p | ∃ Z ∈ traceOneSlice C,
      p.1 - ((n : ℝ) + 1)⁻¹ • Z ∈ C ∧ inner ℝ p.2 Z ≤ a - ((m : ℝ) + 1)⁻¹}
  have hSub_meas : ∀ m n, MeasurableSet (Sub m n) := fun m n ↦
    (isClosed_exists_mem_of_isCompact hD₁_comp
      (isClosed_stepSub_and_inner_le hC (((n : ℝ) + 1)⁻¹) (a - ((m : ℝ) + 1)⁻¹))).measurableSet
  have hpre : rayDecompOptVal C ⁻¹' Set.Iio a =
      (Active ∩ ⋃ m : ℕ, ⋃ n : ℕ, Sub m n) ∪ (if (0 : ℝ) < a then Activeᶜ else ∅) := by
    ext p
    by_cases hp : p ∈ Active
    · have hval : rayDecompOptVal C p =
          sInf ((fun Z ↦ inner ℝ p.2 Z) '' traceOneSlice (C.minFace p.1 : PointedCone ℝ E)) := by
        change (if p.1 ∈ C ∧ p.1 ≠ 0 then _ else 0) = _
        split_ifs with h
        · rfl
        · exact False.elim (h hp)
      let F : PointedCone ℝ E := (C.minFace p.1 : PointedCone ℝ E)
      have hF_spec : IsSpectrahedralCone F :=
        isSpectrahedralCone_of_isFaceOf hC (C.isFaceOf_minFace p.1)
      have hKY_ne : (traceOneSlice F).Nonempty :=
        nonempty_traceOneSlice_of_ne_zero hF_spec.le_psdCone (PointedCone.mem_minFace hp.1) hp.2
      have hImg_comp : IsCompact ((fun Z ↦ inner ℝ p.2 Z) '' traceOneSlice F) :=
        (isCompact_traceOneSlice hF_spec.le_psdCone hF_spec.isClosed).image
          (continuous_const.inner continuous_id)
      have hnot_compl : p ∉ (if (0 : ℝ) < a then Activeᶜ else ∅) := by
        split_ifs <;> simp [hp]
      simp only [Set.mem_preimage, Set.mem_Iio, hval, Set.mem_union, hnot_compl, or_false,
        Set.mem_inter_iff, hp, true_and, Set.mem_iUnion, Sub]
      rw [csInf_lt_iff hImg_comp.bddBelow (hKY_ne.image _)]
      constructor
      · rintro ⟨_, ⟨Z, hZ, rfl⟩, hlt⟩
        obtain ⟨hZD₁, n, hn⟩ := (mem_traceOneSlice_minFace_iff hC hp.1).mp hZ
        obtain ⟨m, hm⟩ := exists_nat_gt (a - inner ℝ p.2 Z)⁻¹
        have hle : ((m : ℝ) + 1)⁻¹ ≤ a - inner ℝ p.2 Z := by
          rw [inv_le_comm₀ (by positivity) (sub_pos.mpr hlt)]
          exact hm.le.trans (by exact_mod_cast Nat.le_succ m)
        exact ⟨m, n, Z, hZD₁, hn, by linarith⟩
      · rintro ⟨m, n, Z, hZD₁, hn, hle⟩
        have hZ : Z ∈ traceOneSlice F := (mem_traceOneSlice_minFace_iff hC hp.1).mpr ⟨hZD₁, n, hn⟩
        have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
        exact ⟨inner ℝ p.2 Z, ⟨Z, hZ, rfl⟩, by linarith⟩
    · have hval : rayDecompOptVal C p = 0 := by
        change (if p.1 ∈ C ∧ p.1 ≠ 0 then _ else 0) = 0
        split_ifs with h
        · exact False.elim (hp h)
        · rfl
      simp only [Set.mem_preimage, Set.mem_Iio, hval, Set.mem_union, Set.mem_inter_iff, hp,
        false_and, false_or]
      split_ifs with ha <;> simp [hp, ha]
  rw [hpre]
  refine (hAct_meas.inter (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun n ↦
    hSub_meas m n)).union ?_
  split_ifs
  · exact hAct_meas.compl
  · exact MeasurableSet.empty

private lemma measurableSet_nonempty_minimizerSet_inter {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {F : Set (Matrix.SymmFrobenius ι)} (hF : IsClosed F) :
    MeasurableSet {p : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι |
      p.1 ∈ C ∧ p.1 ≠ 0 ∧ (rayDecompMinimizerSet C p.1 p.2 ∩ F).Nonempty} := by
  let E := Matrix.SymmFrobenius ι
  let Active : Set (E × E) := {p | p.1 ∈ C ∧ p.1 ≠ 0}
  let DF : Set E := traceOneSlice C ∩ F
  have hDF_comp : IsCompact DF :=
    (isCompact_traceOneSlice hC.le_psdCone hC.isClosed).inter_right hF
  have hVal_meas : Measurable (rayDecompOptVal C) := measurable_rayDecompOptVal hC
  let Cond : ℕ → ℚ → Set (E × E) := fun n q ↦
    (rayDecompOptVal C ⁻¹' Set.Iio (q : ℝ))ᶜ ∪
      {p | ∃ Z ∈ DF, p.1 - ((n : ℝ) + 1)⁻¹ • Z ∈ C ∧ inner ℝ p.2 Z ≤ (q : ℝ)}
  have hCond_meas : ∀ n q, MeasurableSet (Cond n q) := fun n q ↦
    (hVal_meas measurableSet_Iio).compl.union
      (isClosed_exists_mem_of_isCompact hDF_comp
        (isClosed_stepSub_and_inner_le hC (((n : ℝ) + 1)⁻¹) (q : ℝ))).measurableSet
  have heq : {p : E × E | p.1 ∈ C ∧ p.1 ≠ 0 ∧ (rayDecompMinimizerSet C p.1 p.2 ∩ F).Nonempty} =
      Active ∩ ⋃ n : ℕ, ⋂ q : ℚ, Cond n q := by
    ext p
    constructor
    · rintro ⟨hp1, hp2, M, hM_min, hMF⟩
      refine ⟨⟨hp1, hp2⟩, Set.mem_iUnion.mpr ?_⟩
      obtain ⟨hM_slice, hM_le⟩ := (mem_rayDecompMinimizerSet_iff_le_optVal hC hp1 hp2).mp hM_min
      obtain ⟨hM_D₁, n, hn⟩ := (mem_traceOneSlice_minFace_iff hC hp1).mp hM_slice
      refine ⟨n, Set.mem_iInter.mpr fun q ↦ ?_⟩
      by_cases hq : rayDecompOptVal C p < (q : ℝ)
      · exact Or.inr ⟨M, ⟨hM_D₁, hMF⟩, hn, hM_le.trans hq.le⟩
      · exact Or.inl hq
    · rintro ⟨⟨hp1, hp2⟩, hmem⟩
      obtain ⟨n, hnq⟩ := Set.mem_iUnion.mp hmem
      refine ⟨hp1, hp2, ?_⟩
      have hex : ∀ m : ℕ, ∃ Z ∈ DF, p.1 - ((n : ℝ) + 1)⁻¹ • Z ∈ C ∧
          inner ℝ p.2 Z ≤ rayDecompOptVal C p + ((m : ℝ) + 1)⁻¹ := fun m ↦ by
        obtain ⟨q, hq_gt, hq_lt⟩ :=
          exists_rat_btwn (lt_add_of_pos_right (rayDecompOptVal C p)
            (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹))
        rcases Set.mem_iInter.mp hnq q with hnot | ⟨Z, hZ, hnZ, hle⟩
        · exact False.elim (hnot hq_gt)
        · exact ⟨Z, hZ, hnZ, hle.trans hq_lt.le⟩
      choose Z hZDF hnZ hZ_le using hex
      obtain ⟨M, hMDF, φ, hφ_mono, hφ_lim⟩ := hDF_comp.tendsto_subseq hZDF
      have hnM : p.1 - ((n : ℝ) + 1)⁻¹ • M ∈ C :=
        hC.isClosed.mem_of_tendsto
          (tendsto_const_nhds.sub (tendsto_const_nhds.smul hφ_lim))
          (Filter.Eventually.of_forall fun l ↦ hnZ (φ l))
      have hM_slice : M ∈ traceOneSlice (C.minFace p.1 : PointedCone ℝ E) :=
        (mem_traceOneSlice_minFace_iff hC hp1).mpr ⟨hMDF.1, n, hnM⟩
      have hM_le : inner ℝ p.2 M ≤ rayDecompOptVal C p :=
        le_of_tendsto_of_tendsto (tendsto_const_nhds.inner hφ_lim)
          ((tendsto_add_inv_nat_add_one (rayDecompOptVal C p)).comp hφ_mono.tendsto_atTop)
          (Filter.Eventually.of_forall fun l ↦ hZ_le (φ l))
      exact ⟨M, (mem_rayDecompMinimizerSet_iff_le_optVal hC hp1 hp2).mpr ⟨hM_slice, hM_le⟩, hMDF.2⟩
  rw [heq]
  exact (measurableSet_activeDomain hC).inter
    (MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun q ↦ hCond_meas n q)

private def rayDecompUniqSet {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι)) :
    Set (Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι) :=
  {p | p.1 ∈ C ∧ p.1 ≠ 0 ∧ ∃ M, rayDecompMinimizerSet C p.1 p.2 = {M}}

private lemma measurableSet_rayDecompUniqSet {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C) :
    MeasurableSet (rayDecompUniqSet C) := by
  let E := Matrix.SymmFrobenius ι
  let Active : Set (E × E) := {p | p.1 ∈ C ∧ p.1 ≠ 0}
  have hD₁_comp : IsCompact (traceOneSlice C) := isCompact_traceOneSlice hC.le_psdCone hC.isClosed
  have hVal_meas : Measurable (rayDecompOptVal C) := measurable_rayDecompOptVal hC
  let Δ : ℕ → Set (E × E) := fun k ↦
    (traceOneSlice C ×ˢ traceOneSlice C) ∩ {z | ((k : ℝ) + 1)⁻¹ ≤ dist z.1 z.2}
  have hΔ_comp : ∀ k, IsCompact (Δ k) := fun k ↦
    (hD₁_comp.prod hD₁_comp).inter_right
      (isClosed_le (f := fun _ : E × E ↦ ((k : ℝ) + 1)⁻¹) (g := fun z : E × E ↦ dist z.1 z.2)
        continuous_const continuous_dist)
  let PairCond : ℕ → ℕ → ℕ → ℚ → Set (E × E) := fun k n₁ n₂ q ↦
    (rayDecompOptVal C ⁻¹' Set.Iio (q : ℝ))ᶜ ∪
      {p | ∃ z ∈ Δ k, p.1 - ((n₁ : ℝ) + 1)⁻¹ • z.1 ∈ C ∧ p.1 - ((n₂ : ℝ) + 1)⁻¹ • z.2 ∈ C ∧
        inner ℝ p.2 z.1 ≤ (q : ℝ) ∧ inner ℝ p.2 z.2 ≤ (q : ℝ)}
  have hPair_meas : ∀ k n₁ n₂ q, MeasurableSet (PairCond k n₁ n₂ q) := fun k n₁ n₂ q ↦ by
    have hcl₁ : IsClosed {w : (E × E) × (E × E) | w.1.1 - ((n₁ : ℝ) + 1)⁻¹ • w.2.1 ∈ C} :=
      hC.isClosed.preimage (f := fun w : (E × E) × (E × E) ↦ w.1.1 - ((n₁ : ℝ) + 1)⁻¹ • w.2.1)
        (continuous_fst.fst.sub ((continuous_const (y := ((n₁ : ℝ) + 1)⁻¹)).smul
          continuous_snd.fst))
    have hcl₂ : IsClosed {w : (E × E) × (E × E) | w.1.1 - ((n₂ : ℝ) + 1)⁻¹ • w.2.2 ∈ C} :=
      hC.isClosed.preimage (f := fun w : (E × E) × (E × E) ↦ w.1.1 - ((n₂ : ℝ) + 1)⁻¹ • w.2.2)
        (continuous_fst.fst.sub ((continuous_const (y := ((n₂ : ℝ) + 1)⁻¹)).smul
          continuous_snd.snd))
    have hcl₃ : IsClosed {w : (E × E) × (E × E) | inner ℝ w.1.2 w.2.1 ≤ (q : ℝ)} :=
      isClosed_le (f := fun w : (E × E) × (E × E) ↦ inner ℝ w.1.2 w.2.1) (g := fun _ ↦ (q : ℝ))
        (continuous_fst.snd.inner continuous_snd.fst) continuous_const
    have hcl₄ : IsClosed {w : (E × E) × (E × E) | inner ℝ w.1.2 w.2.2 ≤ (q : ℝ)} :=
      isClosed_le (f := fun w : (E × E) × (E × E) ↦ inner ℝ w.1.2 w.2.2) (g := fun _ ↦ (q : ℝ))
        (continuous_fst.snd.inner continuous_snd.snd) continuous_const
    have hcl : IsClosed {w : (E × E) × (E × E) |
        w.1.1 - ((n₁ : ℝ) + 1)⁻¹ • w.2.1 ∈ C ∧ w.1.1 - ((n₂ : ℝ) + 1)⁻¹ • w.2.2 ∈ C ∧
          inner ℝ w.1.2 w.2.1 ≤ (q : ℝ) ∧ inner ℝ w.1.2 w.2.2 ≤ (q : ℝ)} :=
      hcl₁.inter (hcl₂.inter (hcl₃.inter hcl₄))
    exact (hVal_meas measurableSet_Iio).compl.union
      (isClosed_exists_mem_of_isCompact (hΔ_comp k) hcl).measurableSet
  let Mult : Set (E × E) := ⋃ k : ℕ, ⋃ n₁ : ℕ, ⋃ n₂ : ℕ, ⋂ q : ℚ, PairCond k n₁ n₂ q
  have hMult_meas : MeasurableSet Mult :=
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun n₁ ↦
      MeasurableSet.iUnion fun n₂ ↦ MeasurableSet.iInter fun q ↦ hPair_meas k n₁ n₂ q
  have heq : rayDecompUniqSet C = Active ∩ Multᶜ := by
    ext p
    constructor
    · rintro ⟨hp1, hp2, M, huniq⟩
      refine ⟨⟨hp1, hp2⟩, fun hmult ↦ ?_⟩
      obtain ⟨k, hk_mem⟩ := Set.mem_iUnion.mp hmult
      obtain ⟨n₁, hn₁_mem⟩ := Set.mem_iUnion.mp hk_mem
      obtain ⟨n₂, hn₂_mem⟩ := Set.mem_iUnion.mp hn₁_mem
      have hex : ∀ m : ℕ, ∃ z ∈ Δ k,
          p.1 - ((n₁ : ℝ) + 1)⁻¹ • z.1 ∈ C ∧ p.1 - ((n₂ : ℝ) + 1)⁻¹ • z.2 ∈ C ∧
          inner ℝ p.2 z.1 ≤ rayDecompOptVal C p + ((m : ℝ) + 1)⁻¹ ∧
          inner ℝ p.2 z.2 ≤ rayDecompOptVal C p + ((m : ℝ) + 1)⁻¹ := fun m ↦ by
        obtain ⟨q, hq_gt, hq_lt⟩ :=
          exists_rat_btwn (lt_add_of_pos_right (rayDecompOptVal C p)
            (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹))
        rcases Set.mem_iInter.mp hn₂_mem q with hnot | ⟨z, hz, hn₁, hn₂, hle₁, hle₂⟩
        · exact False.elim (hnot hq_gt)
        · exact ⟨z, hz, hn₁, hn₂, hle₁.trans hq_lt.le, hle₂.trans hq_lt.le⟩
      choose z hzΔ hn₁ hn₂ hle₁ hle₂ using hex
      obtain ⟨w, hwΔ, φ, hφ_mono, hφ_lim⟩ := (hΔ_comp k).tendsto_subseq hzΔ
      have hφ_fst : Filter.Tendsto (fun l ↦ (z (φ l)).1) Filter.atTop (𝓝 w.1) :=
        (continuous_fst.tendsto w).comp hφ_lim
      have hφ_snd : Filter.Tendsto (fun l ↦ (z (φ l)).2) Filter.atTop (𝓝 w.2) :=
        (continuous_snd.tendsto w).comp hφ_lim
      have hw₁_C : p.1 - ((n₁ : ℝ) + 1)⁻¹ • w.1 ∈ C :=
        hC.isClosed.mem_of_tendsto
          (tendsto_const_nhds.sub (tendsto_const_nhds.smul hφ_fst))
          (Filter.Eventually.of_forall fun l ↦ hn₁ (φ l))
      have hw₂_C : p.1 - ((n₂ : ℝ) + 1)⁻¹ • w.2 ∈ C :=
        hC.isClosed.mem_of_tendsto
          (tendsto_const_nhds.sub (tendsto_const_nhds.smul hφ_snd))
          (Filter.Eventually.of_forall fun l ↦ hn₂ (φ l))
      have hw₁_le : inner ℝ p.2 w.1 ≤ rayDecompOptVal C p :=
        le_of_tendsto_of_tendsto (tendsto_const_nhds.inner hφ_fst)
          ((tendsto_add_inv_nat_add_one (rayDecompOptVal C p)).comp hφ_mono.tendsto_atTop)
          (Filter.Eventually.of_forall fun l ↦ hle₁ (φ l))
      have hw₂_le : inner ℝ p.2 w.2 ≤ rayDecompOptVal C p :=
        le_of_tendsto_of_tendsto (tendsto_const_nhds.inner hφ_snd)
          ((tendsto_add_inv_nat_add_one (rayDecompOptVal C p)).comp hφ_mono.tendsto_atTop)
          (Filter.Eventually.of_forall fun l ↦ hle₂ (φ l))
      have hw₁_min : w.1 ∈ rayDecompMinimizerSet C p.1 p.2 :=
        (mem_rayDecompMinimizerSet_iff_le_optVal hC hp1 hp2).mpr
          ⟨(mem_traceOneSlice_minFace_iff hC hp1).mpr ⟨hwΔ.1.1, n₁, hw₁_C⟩, hw₁_le⟩
      have hw₂_min : w.2 ∈ rayDecompMinimizerSet C p.1 p.2 :=
        (mem_rayDecompMinimizerSet_iff_le_optVal hC hp1 hp2).mpr
          ⟨(mem_traceOneSlice_minFace_iff hC hp1).mpr ⟨hwΔ.1.2, n₂, hw₂_C⟩, hw₂_le⟩
      have hw₁_eq : w.1 = M := Set.mem_singleton_iff.mp (huniq ▸ hw₁_min)
      have hw₂_eq : w.2 = M := Set.mem_singleton_iff.mp (huniq ▸ hw₂_min)
      have hdist : ((k : ℝ) + 1)⁻¹ ≤ dist w.1 w.2 := hwΔ.2
      rw [hw₁_eq, hw₂_eq, dist_self] at hdist
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    · rintro ⟨⟨hp1, hp2⟩, hno⟩
      obtain ⟨M, hM⟩ := nonempty_rayDecompMinimizerSet hC hp1 hp2 p.2
      refine ⟨hp1, hp2, M, Set.ext fun W ↦
        ⟨fun hW ↦ Set.mem_singleton_iff.mpr ?_, fun hWM ↦ hWM.symm ▸ hM⟩⟩
      by_contra hne
      obtain ⟨k, hk⟩ := exists_nat_gt (dist W M)⁻¹
      have hdist : ((k : ℝ) + 1)⁻¹ ≤ dist W M := by
        rw [inv_le_comm₀ (by positivity) (dist_pos.mpr hne)]
        exact hk.le.trans (by exact_mod_cast Nat.le_succ k)
      obtain ⟨hW_sl, hW_le⟩ := (mem_rayDecompMinimizerSet_iff_le_optVal hC hp1 hp2).mp hW
      obtain ⟨hM_sl, hM_le⟩ := (mem_rayDecompMinimizerSet_iff_le_optVal hC hp1 hp2).mp hM
      obtain ⟨hW_D₁, n₁, hn₁⟩ := (mem_traceOneSlice_minFace_iff hC hp1).mp hW_sl
      obtain ⟨hM_D₁, n₂, hn₂⟩ := (mem_traceOneSlice_minFace_iff hC hp1).mp hM_sl
      refine hno (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨n₁, Set.mem_iUnion.mpr ⟨n₂,
        Set.mem_iInter.mpr fun q ↦ ?_⟩⟩⟩)
      by_cases hq : rayDecompOptVal C p < (q : ℝ)
      · exact Or.inr ⟨(W, M), ⟨⟨hW_D₁, hM_D₁⟩, hdist⟩, hn₁, hn₂,
          hW_le.trans hq.le, hM_le.trans hq.le⟩
      · exact Or.inl hq
  rw [heq]
  exact (measurableSet_activeDomain hC).inter hMult_meas.compl

private noncomputable def rayDecompGoodMin {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι))
    (p : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι) : Matrix.SymmFrobenius ι := by
  classical
  exact if p ∈ rayDecompUniqSet C then rayDecompMinimizer C p.1 p.2 else 0

private lemma measurable_rayDecompGoodMin {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C) :
    Measurable (rayDecompGoodMin C) := by
  classical
  let E := Matrix.SymmFrobenius ι
  have hU_meas : MeasurableSet (rayDecompUniqSet C) := measurableSet_rayDecompUniqSet hC
  have hmeas_gen :
      @Measurable (E × E) E _ (MeasurableSpace.generateFrom {F : Set E | IsClosed F})
        (rayDecompGoodMin C) := by
    refine measurable_generateFrom fun F hF ↦ ?_
    have hpre : rayDecompGoodMin C ⁻¹' F =
        (rayDecompUniqSet C ∩
          {p | p.1 ∈ C ∧ p.1 ≠ 0 ∧ (rayDecompMinimizerSet C p.1 p.2 ∩ F).Nonempty}) ∪
        (if (0 : E) ∈ F then (rayDecompUniqSet C)ᶜ else ∅) := by
      ext p
      by_cases hp : p ∈ rayDecompUniqSet C
      · obtain ⟨hp1, hp2, M, huniq⟩ := hp
        have hp' : p ∈ rayDecompUniqSet C := ⟨hp1, hp2, M, huniq⟩
        have hval : rayDecompGoodMin C p = M := by
          change (if p ∈ rayDecompUniqSet C then _ else 0) = M
          split_ifs
          exact rayDecompMinimizer_eq_of_singleton huniq
        constructor
        · intro hMF
          rw [Set.mem_preimage, hval] at hMF
          exact Or.inl ⟨hp', hp1, hp2, M, huniq.symm ▸ Set.mem_singleton M, hMF⟩
        · rintro (⟨_, _, _, W, hW_min, hWF⟩ | h0branch)
          · have hWM : W = M := Set.mem_singleton_iff.mp (huniq ▸ hW_min)
            rw [Set.mem_preimage, hval, ← hWM]; exact hWF
          · split_ifs at h0branch
            · exact False.elim (h0branch hp')
            · exact False.elim h0branch
      · have hval : rayDecompGoodMin C p = 0 := by
          change (if p ∈ rayDecompUniqSet C then _ else 0) = 0
          split_ifs; rfl
        constructor
        · intro h0F
          rw [Set.mem_preimage, hval] at h0F
          refine Or.inr ?_
          split_ifs with h0'
          · exact hp
          · exact False.elim (h0' h0F)
        · rintro (⟨hp', _⟩ | h0branch)
          · exact False.elim (hp hp')
          · split_ifs at h0branch with h0F
            · rw [Set.mem_preimage, hval]; exact h0F
            · exact False.elim h0branch
    rw [hpre]
    refine (hU_meas.inter (measurableSet_nonempty_minimizerSet_inter hC hF)).union ?_
    split_ifs
    · exact hU_meas.compl
    · exact MeasurableSet.empty
  have hm_eq : instMeasurableSpaceSymmFrobenius ι =
      MeasurableSpace.generateFrom {F : Set E | IsClosed F} :=
    (instBorelSpaceSymmFrobenius ι).measurable_eq.trans borel_eq_generateFrom_isClosed
  exact hm_eq.symm ▸ hmeas_gen

private noncomputable def rayDecompGoodStepSize {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι))
    (p : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι) : ℝ := by
  classical
  exact if p.1 ∈ C ∧ p.1 ≠ 0 ∧
      p.2 ∈ traceOneSlice (C.minFace p.1 : PointedCone ℝ (Matrix.SymmFrobenius ι)) then
    rayDecompStepSize C p.1 p.2
  else 0

private lemma measurable_rayDecompGoodStepSize {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C) :
    Measurable (rayDecompGoodStepSize C) := by
  classical
  let E := Matrix.SymmFrobenius ι
  let Γ : Set (E × E) :=
    {p | p.1 ∈ C ∧ p.1 ≠ 0 ∧ p.2 ∈ traceOneSlice (C.minFace p.1 : PointedCone ℝ E)}
  have hΓ_eq : Γ = ({p : E × E | p.1 ∈ C ∧ p.1 ≠ 0} ∩ {p : E × E | p.2 ∈ traceOneSlice C}) ∩
      ⋃ n : ℕ, {p : E × E | p.1 - ((n : ℝ) + 1)⁻¹ • p.2 ∈ C} := by
    ext p
    simp only [Γ, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦
      ⟨⟨⟨h1, h2⟩, ((mem_traceOneSlice_minFace_iff hC h1).mp h3).1⟩,
        ((mem_traceOneSlice_minFace_iff hC h1).mp h3).2⟩,
      fun ⟨⟨⟨h1, h2⟩, hD₁⟩, hn⟩ ↦ ⟨h1, h2, (mem_traceOneSlice_minFace_iff hC h1).mpr ⟨hD₁, hn⟩⟩⟩
  have hΓ_meas : MeasurableSet Γ := by
    rw [hΓ_eq]
    have hD₁_cl : IsClosed (traceOneSlice C) :=
      hC.isClosed.inter
        (isClosed_eq (f := fun Y : E ↦ Y.toMatrix.trace) (g := fun _ : E ↦ (1 : ℝ))
          (continuous_trace_symmFrobenius ι) continuous_const)
    exact ((measurableSet_activeDomain hC).inter
      (hD₁_cl.preimage (f := Prod.snd) continuous_snd).measurableSet).inter
      (MeasurableSet.iUnion fun n ↦
        (hC.isClosed.preimage (f := fun p : E × E ↦ p.1 - ((n : ℝ) + 1)⁻¹ • p.2)
          (continuous_fst.sub ((continuous_const (y := ((n : ℝ) + 1)⁻¹)).smul
            continuous_snd))).measurableSet)
  refine measurable_of_Ici fun a ↦ ?_
  by_cases ha : a ≤ 0
  · have huniv : rayDecompGoodStepSize C ⁻¹' Set.Ici a = Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
      change a ≤ (if p.1 ∈ C ∧ p.1 ≠ 0 ∧ p.2 ∈ traceOneSlice (C.minFace p.1 : PointedCone ℝ E)
        then rayDecompStepSize C p.1 p.2 else 0)
      split_ifs with hp
      · exact ha.trans (rayDecompStepSet_eq_Icc_and_pos hC hp.1 hp.2.2).2.1.le
      · exact ha
    rw [huniv]
    exact MeasurableSet.univ
  · push Not at ha
    have hpre : rayDecompGoodStepSize C ⁻¹' Set.Ici a = Γ ∩ {p | p.1 - a • p.2 ∈ C} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_inter_iff]
      change a ≤ (if p.1 ∈ C ∧ p.1 ≠ 0 ∧ p.2 ∈ traceOneSlice (C.minFace p.1 : PointedCone ℝ E)
        then rayDecompStepSize C p.1 p.2 else 0) ↔ _
      split_ifs with hp
      · obtain ⟨hIcc, _, _, _⟩ := rayDecompStepSet_eq_Icc_and_pos hC hp.1 hp.2.2
        have hcone := rayDecompStepSet_eq_cone hp.1 (PointedCone.mem_of_mem_minFace hp.2.2.1)
        have hiff : a ∈ Set.Icc 0 (rayDecompStepSize C p.1 p.2) ↔ p.1 - a • p.2 ∈ C := by
          rw [← hIcc, hcone]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨ha.le, h⟩⟩
        exact ⟨fun hle ↦ ⟨hp, hiff.mp ⟨ha.le, hle⟩⟩, fun ⟨_, hC_mem⟩ ↦ (hiff.mpr hC_mem).2⟩
      · exact ⟨fun hle ↦ absurd (ha.trans_le hle) (lt_irrefl 0), fun ⟨h, _⟩ ↦ absurd h hp⟩
    rw [hpre]
    exact hΓ_meas.inter
      (hC.isClosed.preimage (f := fun p : E × E ↦ p.1 - a • p.2)
        (continuous_fst.sub ((continuous_const (y := a)).smul continuous_snd))).measurableSet

private noncomputable def rayDecompGoodStep {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι))
    (p : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι) : Matrix.SymmFrobenius ι := by
  classical
  exact if p ∈ rayDecompUniqSet C then
    let M := rayDecompGoodMin C p
    p.1 - rayDecompGoodStepSize C (p.1, M) • M
  else 0

private lemma measurable_rayDecompGoodStep {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C) :
    Measurable (rayDecompGoodStep C) := by
  classical
  let E := Matrix.SymmFrobenius ι
  have hMin : Measurable (rayDecompGoodMin C) := measurable_rayDecompGoodMin hC
  have hStepSz : Measurable (rayDecompGoodStepSize C) := measurable_rayDecompGoodStepSize hC
  let subSmul : E × (ℝ × E) → E := fun q ↦ q.1 - q.2.1 • q.2.2
  have hSubSmul : Measurable subSmul :=
    (continuous_fst.sub (continuous_snd.fst.smul continuous_snd.snd)).measurable
  have hFormula : Measurable (fun p : E × E ↦
      p.1 - rayDecompGoodStepSize C (p.1, rayDecompGoodMin C p) • rayDecompGoodMin C p) :=
    hSubSmul.comp (measurable_fst.prodMk ((hStepSz.comp (measurable_fst.prodMk hMin)).prodMk hMin))
  exact Measurable.ite (measurableSet_rayDecompUniqSet hC) hFormula measurable_const

private noncomputable def rayDecompGoodPrefixState {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι)) (X : Matrix.SymmFrobenius ι) :
    (k : ℕ) → (Fin k → Matrix.SymmFrobenius ι) → Matrix.SymmFrobenius ι
  | 0 => fun _ ↦ X
  | k + 1 => fun p ↦
    rayDecompGoodStep C
      (rayDecompGoodPrefixState C X k (fun j : Fin k ↦ p j.castSucc), p (Fin.last k))

private lemma measurable_rayDecompGoodPrefixState {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    (X : Matrix.SymmFrobenius ι) :
    ∀ k : ℕ, Measurable (rayDecompGoodPrefixState C X k)
  | 0 => measurable_const
  | k + 1 => by
    have hStep := measurable_rayDecompGoodStep hC
    have ih := measurable_rayDecompGoodPrefixState hC X k
    have hInit : Measurable (fun (p : Fin (k + 1) → Matrix.SymmFrobenius ι) (j : Fin k) ↦
        p j.castSucc) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
    have hLast : Measurable (fun p : Fin (k + 1) → Matrix.SymmFrobenius ι ↦ p (Fin.last k)) :=
      measurable_pi_apply (Fin.last k)
    exact hStep.comp ((ih.comp hInit).prodMk hLast)

private lemma isExtremeRay_of_rayDecompMinimizerSet_eq_singleton {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {Y c M : Matrix.SymmFrobenius ι} (huniq : rayDecompMinimizerSet C Y c = {M}) :
    IsExtremeRay C M := by
  let F : PointedCone ℝ (Matrix.SymmFrobenius ι) := (C.minFace Y : PointedCone ℝ _)
  have hF_spec : IsSpectrahedralCone F := isSpectrahedralCone_of_isFaceOf hC (C.isFaceOf_minFace Y)
  have hM_mem : M ∈ traceOneSlice F ∧ ∀ W ∈ traceOneSlice F, inner ℝ c M ≤ inner ℝ c W :=
    mem_rayDecompMinimizerSet_iff.mp (huniq.symm ▸ Set.mem_singleton M)
  have hM_ext : M ∈ (traceOneSlice F).extremePoints ℝ := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hM_mem.1, fun M₁ hM₁ M₂ hM₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have h1 : inner ℝ c M ≤ inner ℝ c M₁ := hM_mem.2 M₁ hM₁
    have h2 : inner ℝ c M ≤ inner ℝ c M₂ := hM_mem.2 M₂ hM₂
    have hcomb_in : inner ℝ c M = a * inner ℝ c M₁ + b * inner ℝ c M₂ := by
      rw [← hcomb, inner_add_right, inner_smul_right, inner_smul_right]
    have hM₁_eq : inner ℝ c M₁ = inner ℝ c M := by
      by_contra hne
      have hlt : inner ℝ c M < inner ℝ c M₁ := lt_of_le_of_ne h1 (Ne.symm hne)
      have hgt : inner ℝ c M < a * inner ℝ c M₁ + b * inner ℝ c M₂ := by
        calc inner ℝ c M = a * inner ℝ c M + b * inner ℝ c M := by rw [← add_mul, hab, one_mul]
          _ < a * inner ℝ c M₁ + b * inner ℝ c M₂ :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
                (mul_le_mul_of_nonneg_left h2 hb.le)
      linarith
    have hM₁_in : M₁ ∈ rayDecompMinimizerSet C Y c :=
      ⟨hM₁, fun W hW ↦ hM₁_eq.trans_le (hM_mem.2 W hW)⟩
    rwa [huniq, Set.mem_singleton_iff] at hM₁_in
  exact ((mem_extremePoints_traceOneSlice_iff_isExtremeRay hF_spec.le_psdCone hM_mem.1).mp
    hM_ext).of_isFaceOf (C.isFaceOf_minFace Y)

-- Theorem 3 (`\label{thm:ray:correctness}`)
/-- If `C` is a spectrahedral cone in `Matrix.SymmFrobenius ι`, `X ∈ C`, and `(B_k)_{k ∈ ℕ}` is an
independent sequence of symmetric random matrices whose laws are absolutely continuous with respect
to Lebesgue/Haar measure `volume` on `Matrix.SymmFrobenius ι` (`∀ k, Measure.map (B k) P ≪ volume`),
then deterministically the algorithm terminates in `r = rayDecompLength C X (B · ω) ≤ rank(X) ≤ |ι|`
steps, and `P`-almost surely every active linear-SDP subproblem has a unique minimizer `M_k`
generating an extreme ray of `C` with positive weight `t_k > 0` and exact decomposition
`X = ∑_{k < r} t_k • M_k`. -/
theorem ae_rayDecomp_extremeRays {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {X : Matrix.SymmFrobenius ι} (hXC : X ∈ C)
    {B : ℕ → Ω → Matrix.SymmFrobenius ι}
    (hB_meas : ∀ k, Measurable (B k))
    (hB_indep : iIndepFun B P)
    (hB_ac : ∀ k, Measure.map (B k) P ≪ (volume : Measure (Matrix.SymmFrobenius ι))) :
    ∀ᵐ ω ∂P,
      let b := fun k ↦ B k ω
      let r := rayDecompLength C X b
      r ≤ X.toMatrix.rank ∧
      X.toMatrix.rank ≤ Fintype.card ι ∧
      X = ∑ k ∈ Finset.range r, rayDecompWeight C X b k • rayDecompRay C X b k ∧
      ∀ k < r,
        0 < rayDecompWeight C X b k ∧
        rayDecompMinimizerSet C (rayDecompState C X b k) (b k) = {rayDecompRay C X b k} ∧
        IsExtremeRay C (rayDecompRay C X b k) := by
  classical
  let E := Matrix.SymmFrobenius ι
  let BadPair : Set (E × E) := {p : E × E | p.1 ∈ C ∧ p.1 ≠ 0} ∩ (rayDecompUniqSet C)ᶜ
  have hBad_meas : MeasurableSet BadPair :=
    (measurableSet_activeDomain hC).inter (measurableSet_rayDecompUniqSet hC).compl
  have hΦ_meas : ∀ k, Measurable (rayDecompGoodPrefixState C X k) :=
    measurable_rayDecompGoodPrefixState hC X
  let Xgood : ℕ → Ω → E := fun k ω ↦ rayDecompGoodPrefixState C X k (fun j : Fin k ↦ B j.1 ω)
  have hae_good : ∀ k : ℕ, ∀ᵐ ω ∂P, (Xgood k ω, B k ω) ∉ BadPair := fun k ↦ by
    let S : Finset ℕ := Finset.range k
    let T : Finset ℕ := {k}
    have hST : Disjoint S T := Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
    have hind_tup := hB_indep.indepFun_finset S T hST hB_meas
    let projL : (S → E) → E := fun p ↦
      rayDecompGoodPrefixState C X k (fun j : Fin k ↦ p ⟨j.1, Finset.mem_range.mpr j.2⟩)
    let projR : (T → E) → E := fun p ↦ p ⟨k, Finset.mem_singleton_self k⟩
    have hL_meas : Measurable projL :=
      (hΦ_meas k).comp (measurable_pi_iff.mpr fun j ↦
        measurable_pi_apply (⟨j.1, Finset.mem_range.mpr j.2⟩ : S))
    have hR_meas : Measurable projR :=
      measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : T)
    have hind_k : IndepFun (Xgood k) (B k) P := hind_tup.comp hL_meas hR_meas
    have hXk_meas : Measurable (Xgood k) :=
      (hΦ_meas k).comp (measurable_pi_iff.mpr fun j ↦ hB_meas j.1)
    have : IsFiniteMeasure (P.map (B k)) := P.isFiniteMeasure_map (B k)
    have hmap_prod : P.map (fun ω ↦ (Xgood k ω, B k ω)) =
        (P.map (Xgood k)).prod (P.map (B k)) :=
      hind_k.map_prod_eq_prod_map_map hXk_meas.aemeasurable (hB_meas k).aemeasurable
    rw [MeasureTheory.ae_iff]
    have hpre_eq : {ω : Ω | ¬ (Xgood k ω, B k ω) ∉ BadPair} =
        (fun ω ↦ (Xgood k ω, B k ω)) ⁻¹' BadPair := by
      ext ω
      simp
    rw [hpre_eq, ← Measure.map_apply (hXk_meas.prodMk (hB_meas k)) hBad_meas, hmap_prod,
      Measure.prod_apply hBad_meas]
    have hslice_zero : ∀ Y : E, (P.map (B k)) (Prod.mk Y ⁻¹' BadPair) = 0 := fun Y ↦ by
      by_cases hY : Y ∈ C ∧ Y ≠ 0
      · let F : PointedCone ℝ E := (C.minFace Y : PointedCone ℝ E)
        have hF_spec : IsSpectrahedralCone F :=
          isSpectrahedralCone_of_isFaceOf hC (C.isFaceOf_minFace Y)
        have hKY_ne : (traceOneSlice F).Nonempty :=
          nonempty_traceOneSlice_of_ne_zero hF_spec.le_psdCone (PointedCone.mem_minFace hY.1) hY.2
        have hKY_comp : IsCompact (traceOneSlice F) :=
          isCompact_traceOneSlice hF_spec.le_psdCone hF_spec.isClosed
        have hae_vol :=
          ae_unique_argmin_mem_extremePoints hKY_ne hKY_comp (μ := (volume : Measure E))
        rw [MeasureTheory.ae_iff] at hae_vol
        refine hB_ac k (measure_mono_null (fun c hc ↦ ?_) hae_vol)
        rintro ⟨M, -, huniq⟩
        exact hc.2 ⟨hY.1, hY.2, M, huniq⟩
      · have hemp : Prod.mk Y ⁻¹' BadPair = ∅ := by
          ext c
          exact ⟨fun hc ↦ hY hc.1, False.elim⟩
        rw [hemp, measure_empty]
    simp_rw [hslice_zero, lintegral_zero]
  filter_upwards [ae_all_iff.mpr hae_good] with ω hω
  let b := fun k ↦ B k ω
  let r := rayDecompLength C X b
  have hstate_eq : ∀ k : ℕ, rayDecompState C X b k = Xgood k ω := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hXgood_succ : Xgood (k + 1) ω = rayDecompGoodStep C (Xgood k ω, b k) := rfl
      rw [hXgood_succ, ← ih]
      let Xk := rayDecompState C X b k
      have hXk_C : Xk ∈ C := rayDecompState_mem hC hXC b k
      by_cases hXk0 : Xk = 0
      · have hnotU : (Xk, b k) ∉ rayDecompUniqSet C := fun hU ↦ hU.2.1 hXk0
        have hgood0 : rayDecompGoodStep C (Xk, b k) = 0 := by
          change (if (Xk, b k) ∈ rayDecompUniqSet C then _ else 0) = 0
          split_ifs
          rfl
        rw [rayDecompState_eq_zero_of_le hXk0 (Nat.le_succ k), hgood0]
      · have hU : (Xk, b k) ∈ rayDecompUniqSet C := by
          by_contra hnotU
          refine hω k ⟨⟨ih ▸ hXk_C, ih ▸ hXk0⟩, fun h ↦ hnotU ?_⟩
          dsimp only [Xk]; rwa [ih]
        have hMin_eq : rayDecompGoodMin C (Xk, b k) = rayDecompMinimizer C Xk (b k) := by
          change (if (Xk, b k) ∈ rayDecompUniqSet C then _ else 0) = _
          split_ifs
          rfl
        have hMk_sl := (rayDecompMinimizer_mem hC hXk_C hXk0 (b k)).1
        have hSz_eq : rayDecompGoodStepSize C (Xk, rayDecompMinimizer C Xk (b k)) =
            rayDecompStepSize C Xk (rayDecompMinimizer C Xk (b k)) := by
          change (if Xk ∈ C ∧ Xk ≠ 0 ∧ _ then _ else 0) = _
          split_ifs with h
          · rfl
          · exact False.elim (h ⟨hXk_C, hXk0, hMk_sl⟩)
        have hgood : rayDecompGoodStep C (Xk, b k) =
            Xk - rayDecompStepSize C Xk (rayDecompMinimizer C Xk (b k)) •
              rayDecompMinimizer C Xk (b k) := by
          change (if (Xk, b k) ∈ rayDecompUniqSet C then _ else 0) = _
          split_ifs
          dsimp only
          rw [hMin_eq, hSz_eq]
        rw [rayDecompState_succ, rayDecompWeight_of_ne_zero hXk0, rayDecompRay_of_ne_zero hXk0,
          hgood]
  obtain ⟨_, hr_le, hrank_le, hne⟩ := rayDecompLength_spec hC hXC b
  obtain ⟨hsum, hpos_mem⟩ := eq_sum_rayDecomp_and_weight_pos hC hXC b
  refine ⟨hr_le, hrank_le, hsum, fun k hk ↦ ?_⟩
  have hXk_ne : rayDecompState C X b k ≠ 0 := hne k hk
  have hXk_C : rayDecompState C X b k ∈ C := rayDecompState_mem hC hXC b k
  have hU : (rayDecompState C X b k, b k) ∈ rayDecompUniqSet C := by
    by_contra hnotU
    refine hω k ⟨⟨hstate_eq k ▸ hXk_C, hstate_eq k ▸ hXk_ne⟩, fun h ↦ hnotU ?_⟩
    rwa [hstate_eq k]
  obtain ⟨_, _, M, huniq⟩ := hU
  have hray_eq : rayDecompRay C X b k = M :=
    (rayDecompRay_of_ne_zero hXk_ne).trans (rayDecompMinimizer_eq_of_singleton huniq)
  exact ⟨(hpos_mem k hk).1, hray_eq ▸ huniq,
    hray_eq.symm ▸ isExtremeRay_of_rayDecompMinimizerSet_eq_singleton hC huniq⟩

end ProbabilisticCorrectness

end Papers.arxiv_2605_06854
