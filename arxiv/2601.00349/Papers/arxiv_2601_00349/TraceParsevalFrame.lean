module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Tian, "Random Frame Decompositions from Weighted Residual Flows", arXiv:2601.00349
(2026-01-01), https://arxiv.org/abs/2601.00349. Original paper copyright (c) 2026 James Tian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2601_00349.SpectralAtoms
public import Papers.arxiv_2601_00349.TraceExtinction

import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Global Random WR Parseval-Type Frame

This module formalizes Section 7.3 of James Tian, *Random Frame Decompositions from Weighted
Residual Flows* (`arXiv:2601.00349`), combining almost-sure trace extinction (`wrLimit R₀ P ω = 0`)
with the spectral atom decomposition of the dissipated operators `wrBranchDissipated` to obtain an
operator-level random Parseval-type frame decomposition:

1. **Pathwise deterministic frame and SOT reconstruction**: whenever `wrLimit R₀ P ω = 0`, the
   dissipated operators sum in the strong operator topology to `R₀`, the squared-inner-product
   series against `wrBranchAtom R₀ P ω` converges both as a monotone double series and
   unconditionally over `Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω` to `re ⟪x, R₀ x⟫`, the combined
   atom family is an `‖R₀‖`-Bessel family with frame operator `R₀`, and its closed linear span
   coincides with `wrInitialSupport R₀`.
2. **Subspace Parseval frame specialization**: when `R₀ = K.starProjection` for an orthogonally
   complemented closed subspace `K` with `IsTraceClassOp K.starProjection`, every atom lies in `K`
   (`Papers.arxiv_2601_00349.wrSubspaceBranchAtom`), giving an honest `IsParsevalFrame ℂ` on `↥K`
   whenever `wrLimit K.starProjection P ω = 0`.
3. **Probabilistic full-measure theorem and witnesses**: `thm_7_3_trace_parseval_frame`,
   `thm_7_3_trace_parseval_frame_of_hasLeakage`, and `thm_7_3_parseval_frame_subspace` produce a
   measurable `ν^tr`-full-measure branch set `Ω₀` without any separability assumption on `H`,
   complemented by a non-commuting projection witness on `EuclideanSpace ℂ (Fin 3)`, an
   infinite-dimensional witness on `ℓ²(ℕ, ℂ)` with `wrInitialSupport D = ⊤`, and a sharpness
   counterexample on `EuclideanSpace ℂ (Fin 2)` when `HasLeakage` fails.

## Main declarations

* `Papers.arxiv_2601_00349.hasSum_wrBranchDissipated_sot_of_wrLimit_eq_zero`,
  `Papers.arxiv_2601_00349.hasSum_wrBranchDissipated_succ_sot_of_wrLimit_eq_zero`,
  `Papers.arxiv_2601_00349.hasSum_re_inner_wrBranchDissipated_of_wrLimit_eq_zero`,
  `Papers.arxiv_2601_00349.hasSum_wrBranchAtom_norm_inner_sq_of_wrLimit_eq_zero`,
  `Papers.arxiv_2601_00349.hasSum_norm_inner_wrBranchAtom_sq_of_wrLimit_eq_zero`,
  `Papers.arxiv_2601_00349.re_inner_eq_tsum_tsum_norm_inner_wrAtom_sq_of_wrLimit_eq_zero`,
  `Papers.arxiv_2601_00349.isBesselFamily_wrBranchAtom_of_wrLimit_eq_zero`,
  `Papers.arxiv_2601_00349.frameCLM_wrBranchAtom_eq_of_wrLimit_eq_zero`,
  `Papers.arxiv_2601_00349.hasSum_wrBranchAtom_inner_smul_of_wrLimit_eq_zero`,
  `Papers.arxiv_2601_00349.topologicalClosure_span_range_wrBranchAtom_eq_of_wrLimit_eq_zero`.
* `Papers.arxiv_2601_00349.wrInitialSupport_starProjection_eq`,
  `Papers.arxiv_2601_00349.wrBranchAtom_mem_of_starProjection`,
  `Papers.arxiv_2601_00349.wrSubspaceBranchAtom`,
  `Papers.arxiv_2601_00349.wrSubspaceBranchAtom_def`,
  `Papers.arxiv_2601_00349.coe_wrSubspaceBranchAtom`,
  `Papers.arxiv_2601_00349.isParsevalFrame_wrSubspaceBranchAtom_of_wrLimit_eq_zero`,
  `Papers.arxiv_2601_00349.hasSum_norm_inner_wrBranchAtom_sq_eq_norm_sq_of_mem`.
* `Papers.arxiv_2601_00349.thm_7_3_trace_parseval_frame_of_hasLeakage`,
  `Papers.arxiv_2601_00349.thm_7_3_trace_parseval_frame`,
  `Papers.arxiv_2601_00349.thm_7_3_parseval_frame_subspace`.
* `Papers.arxiv_2601_00349.exists_wrTraceParsevalFrame_noncommuting_finThree_witness`,
  `Papers.arxiv_2601_00349.exists_wrTraceParsevalFrame_lp_witness`,
  `Papers.arxiv_2601_00349.exists_not_wrLimit_eq_zero_without_leakage`.

## Source correspondence

Corresponds to `wr-frame.tex` (`arXiv:2601.00349`), Section 7.3
(, lines 1544--1696):
* Pathwise SOT telescoping and atomic Parseval-type identities:
  `hasSum_wrBranchDissipated_sot_of_wrLimit_eq_zero`,
  `hasSum_wrBranchDissipated_succ_sot_of_wrLimit_eq_zero`,
  `hasSum_re_inner_wrBranchDissipated_of_wrLimit_eq_zero`,
  `hasSum_wrBranchAtom_norm_inner_sq_of_wrLimit_eq_zero`,
  `hasSum_norm_inner_wrBranchAtom_sq_of_wrLimit_eq_zero`,
  `re_inner_eq_tsum_tsum_norm_inner_wrAtom_sq_of_wrLimit_eq_zero`.
* Frame operator `R₀` and closed linear span `H₀`:
  `isBesselFamily_wrBranchAtom_of_wrLimit_eq_zero`,
  `frameCLM_wrBranchAtom_eq_of_wrLimit_eq_zero`,
  `hasSum_wrBranchAtom_inner_smul_of_wrLimit_eq_zero`,
  `topologicalClosure_span_range_wrBranchAtom_eq_of_wrLimit_eq_zero`.
* Subspace Parseval frame specialization: `wrInitialSupport_starProjection_eq`,
  `wrBranchAtom_mem_of_starProjection`, `wrSubspaceBranchAtom`,
  `isParsevalFrame_wrSubspaceBranchAtom_of_wrLimit_eq_zero`,
  `hasSum_norm_inner_wrBranchAtom_sq_eq_norm_sq_of_mem`.
* Main probabilistic theorem:
  `thm_7_3_trace_parseval_frame_of_hasLeakage`, `thm_7_3_trace_parseval_frame`,
  `thm_7_3_parseval_frame_subspace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_00349

open Filter InnerProductSpace MeasureTheory Topology
open scoped ENNReal InnerProduct InnerProductSpace NNReal ProbabilityTheory lp

universe v

section Deterministic

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {m : ℕ}

/-- Strong operator topology reconstruction `∑' k, Δ_k(ω) x = R₀ x` (indexed from `k = 0`)
along any branch satisfying `wrLimit R₀ P ω = 0`. -/
theorem hasSum_wrBranchDissipated_sot_of_wrLimit_eq_zero {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    {ω : ℕ → Fin m} (hlim : wrLimit R₀ P ω = 0) :
    ∀ x : H, HasSum (fun k ↦ wrBranchDissipated R₀ P ω k x) (R₀ x) := by
  intro x
  simpa [hlim] using hasSum_wrBranchDissipated_sot hR₀ hP ω x

/-- Strong operator topology reconstruction `∑' k, Δ_{k+1}(ω) x = R₀ x` along any branch
satisfying `wrLimit R₀ P ω = 0`. -/
theorem hasSum_wrBranchDissipated_succ_sot_of_wrLimit_eq_zero {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    {ω : ℕ → Fin m} (hlim : wrLimit R₀ P ω = 0) :
    ∀ x : H, HasSum (fun k ↦ wrBranchDissipated R₀ P ω (k + 1) x) (R₀ x) := by
  intro x
  have h0 := hasSum_wrBranchDissipated_sot_of_wrLimit_eq_zero hR₀ hP hlim x
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, wrBranchDissipated_zero,
    zero_apply, sub_zero] at h0
  exact h0

/-- Scalar quadratic-form reconstruction `∑' k, re ⟪x, Δ_{k+1}(ω) x⟫ = re ⟪x, R₀ x⟫` along any
branch satisfying `wrLimit R₀ P ω = 0`. -/
theorem hasSum_re_inner_wrBranchDissipated_of_wrLimit_eq_zero {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    {ω : ℕ → Fin m} (hlim : wrLimit R₀ P ω = 0) :
    ∀ x : H,
      HasSum (fun k ↦ RCLike.re ⟪x, wrBranchDissipated R₀ P ω (k + 1) x⟫_ℂ)
        (RCLike.re ⟪x, R₀ x⟫_ℂ) := by
  intro x
  have hsum0 : HasSum (fun k ↦ wrScalarDiss R₀ P x ω k) (RCLike.re ⟪x, R₀ x⟫_ℂ) := by
    simpa [hlim] using hasSum_wrScalarDiss hR₀ hP ω x
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, wrScalarDiss_zero, sub_zero] at hsum0
  simpa only [wrScalarDiss_def] using hsum0

/-- Unconditional joint Parseval-type sum for `‖⟪wrBranchAtom R₀ P ω p, x⟫‖ ^ 2` over
`Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω` along any branch satisfying `wrLimit R₀ P ω = 0`. -/
theorem hasSum_wrBranchAtom_norm_inner_sq_of_wrLimit_eq_zero {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) {ω : ℕ → Fin m} (hlim : wrLimit R₀ P ω = 0) :
    ∀ x : H,
      HasSum (fun p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω ↦
        ‖⟪wrBranchAtom R₀ P ω p, x⟫_ℂ‖ ^ 2) (RCLike.re ⟪x, R₀ x⟫_ℂ) := by
  intro x
  let f : (Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω) → ℝ := fun p ↦
    ‖⟪wrBranchAtom R₀ P ω p, x⟫_ℂ‖ ^ 2
  have hnonneg : ∀ p, 0 ≤ f p := fun _ ↦ sq_nonneg _
  have hinner : ∀ k : ℕ,
      HasSum (fun r ↦ f ⟨k, r⟩) (RCLike.re ⟪x, wrBranchDissipated R₀ P ω (k + 1) x⟫_ℂ) := by
    intro k
    simpa [f, wrBranchAtom_def, wrScalarDiss_def, norm_inner_symm] using
      hasSum_norm_inner_wrAtom_sq hR₀ hP hTr (k + 1) ω x
  have hinner_sum : ∀ k : ℕ, Summable (fun r ↦ f ⟨k, r⟩) := fun k ↦ (hinner k).summable
  have houter : HasSum (fun k : ℕ ↦ ∑' r, f ⟨k, r⟩) (RCLike.re ⟪x, R₀ x⟫_ℂ) := by
    refine (hasSum_re_inner_wrBranchDissipated_of_wrLimit_eq_zero hR₀ hP hlim x).congr_fun
      fun k ↦ ?_
    exact (hinner k).tsum_eq
  have hf_sum : Summable f := (summable_sigma_of_nonneg hnonneg).mpr ⟨hinner_sum, houter.summable⟩
  have htsum : ∑' p, f p = RCLike.re ⟪x, R₀ x⟫_ℂ := by
    rw [hf_sum.tsum_sigma' hinner_sum]
    exact houter.tsum_eq
  exact htsum ▸ hf_sum.hasSum

/-- Unconditional joint Parseval-type sum in inner-product form `‖⟪x, wrBranchAtom R₀ P ω p⟫‖ ^ 2`
along any branch satisfying `wrLimit R₀ P ω = 0`. -/
theorem hasSum_norm_inner_wrBranchAtom_sq_of_wrLimit_eq_zero {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) {ω : ℕ → Fin m} (hlim : wrLimit R₀ P ω = 0) :
    ∀ x : H,
      HasSum (fun p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω ↦
        ‖⟪x, wrBranchAtom R₀ P ω p⟫_ℂ‖ ^ 2) (RCLike.re ⟪x, R₀ x⟫_ℂ) := by
  intro x
  refine (hasSum_wrBranchAtom_norm_inner_sq_of_wrLimit_eq_zero hR₀ hP hTr hlim x).congr_fun
    fun p ↦ ?_
  rw [norm_inner_symm]

/-- Iterated double-series Parseval-type identity
`re ⟪x, R₀ x⟫ = ∑' k, ∑' r, ‖⟪x, φ_{k+1, r}(ω)⟫‖ ^ 2` when `wrLimit R₀ P ω = 0`. -/
theorem re_inner_eq_tsum_tsum_norm_inner_wrAtom_sq_of_wrLimit_eq_zero {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) {ω : ℕ → Fin m} (hlim : wrLimit R₀ P ω = 0) :
    ∀ x : H,
      RCLike.re ⟪x, R₀ x⟫_ℂ =
        ∑' k : ℕ, ∑' r : wrAtomIndex R₀ P (k + 1) ω,
          ‖⟪x, wrAtom R₀ P (k + 1) ω r⟫_ℂ‖ ^ 2 := by
  intro x
  have houter :=
    (hasSum_re_inner_wrBranchDissipated_of_wrLimit_eq_zero hR₀ hP hlim x).tsum_eq
  rw [← houter]
  refine tsum_congr fun k ↦ ?_
  rw [tsum_norm_inner_wrAtom_sq hR₀ hP hTr (k + 1) ω x, wrScalarDiss_def]

/-- The combined branch atom family `wrBranchAtom R₀ P ω` is an `‖R₀‖`-Bessel family whenever
`wrLimit R₀ P ω = 0`. -/
theorem isBesselFamily_wrBranchAtom_of_wrLimit_eq_zero {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) {ω : ℕ → Fin m} (hlim : wrLimit R₀ P ω = 0) :
    IsBesselFamily ℂ (wrBranchAtom R₀ P ω) ‖R₀‖ := by
  refine isBesselFamily_iff.mpr ⟨norm_nonneg R₀, fun x ↦ ?_⟩
  have hsum := hasSum_wrBranchAtom_norm_inner_sq_of_wrLimit_eq_zero hR₀ hP hTr hlim x
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  calc RCLike.re ⟪x, R₀ x⟫_ℂ
      ≤ ‖⟪x, R₀ x⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ‖x‖ * ‖R₀ x‖ := norm_inner_le_norm x (R₀ x)
    _ ≤ ‖x‖ * (‖R₀‖ * ‖x‖) := mul_le_mul_of_nonneg_left (R₀.le_opNorm x) (norm_nonneg x)
    _ = ‖R₀‖ * ‖x‖ ^ 2 := by ring

/-- When `wrLimit R₀ P ω = 0`, the frame operator of the Bessel family `wrBranchAtom R₀ P ω`
equals `R₀`. -/
theorem frameCLM_wrBranchAtom_eq_of_wrLimit_eq_zero {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) {ω : ℕ → Fin m} (hlim : wrLimit R₀ P ω = 0) :
    (isBesselFamily_wrBranchAtom_of_wrLimit_eq_zero hR₀ hP hTr hlim).frameCLM = R₀ := by
  let hf := isBesselFamily_wrBranchAtom_of_wrLimit_eq_zero hR₀ hP hTr hlim
  ext x
  have hsyn :
      HasSum (fun p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω ↦
        ⟪wrBranchAtom R₀ P ω p, x⟫_ℂ • wrBranchAtom R₀ P ω p) (hf.frameCLM x) := by
    simpa only [hf.frameCLM_apply, hf.analysisCLM_apply] using
      hf.hasSum_synthesisCLM (hf.analysisCLM x)
  have hiter : HasSum (fun k ↦ wrBranchDissipated R₀ P ω (k + 1) x) (hf.frameCLM x) :=
    hsyn.sigma fun k ↦ by
      simpa only [wrBranchAtom_def] using hasSum_inner_smul_wrAtom hR₀ hP hTr (k + 1) ω x
  exact hiter.unique (hasSum_wrBranchDissipated_succ_sot_of_wrLimit_eq_zero hR₀ hP hlim x)

/-- Unconditional atomic vector reconstruction `∑' p, ⟪φ_p, x⟫ • φ_p = R₀ x` in `H` whenever
`wrLimit R₀ P ω = 0`. -/
theorem hasSum_wrBranchAtom_inner_smul_of_wrLimit_eq_zero {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) {ω : ℕ → Fin m} (hlim : wrLimit R₀ P ω = 0) :
    ∀ x : H,
      HasSum (fun p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω ↦
        ⟪wrBranchAtom R₀ P ω p, x⟫_ℂ • wrBranchAtom R₀ P ω p) (R₀ x) := by
  intro x
  let hf := isBesselFamily_wrBranchAtom_of_wrLimit_eq_zero hR₀ hP hTr hlim
  have hframe := frameCLM_wrBranchAtom_eq_of_wrLimit_eq_zero hR₀ hP hTr hlim
  have hsyn :
      HasSum (fun p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω ↦
        ⟪wrBranchAtom R₀ P ω p, x⟫_ℂ • wrBranchAtom R₀ P ω p) (hf.frameCLM x) := by
    simpa only [hf.frameCLM_apply, hf.analysisCLM_apply] using
      hf.hasSum_synthesisCLM (hf.analysisCLM x)
  rwa [hframe] at hsyn

/-- Whenever `wrLimit R₀ P ω = 0`, the closed linear span of the combined branch atom family
`wrBranchAtom R₀ P ω` equals `wrInitialSupport R₀`. -/
theorem topologicalClosure_span_range_wrBranchAtom_eq_of_wrLimit_eq_zero {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) {ω : ℕ → Fin m} (hlim : wrLimit R₀ P ω = 0) :
    (Submodule.span ℂ (Set.range (wrBranchAtom R₀ P ω))).topologicalClosure =
      wrInitialSupport R₀ := by
  refine le_antisymm ?_ ?_
  · refine Submodule.topologicalClosure_minimal
        (s := Submodule.span ℂ (Set.range (wrBranchAtom R₀ P ω))) (t := wrInitialSupport R₀)
        (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨p, rfl⟩
      exact wrBranchAtom_mem_wrInitialSupport hR₀ hP hTr ω p
    · rw [wrInitialSupport_def]
      exact R₀.posSqrt.range.isClosed_topologicalClosure
  · rw [wrInitialSupport_eq_ker_orthogonal hR₀, ← Submodule.orthogonal_orthogonal_eq_closure]
    refine Submodule.orthogonal_le fun y hy ↦ ?_
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have horth : ∀ p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω,
        ⟪wrBranchAtom R₀ P ω p, y⟫_ℂ = 0 :=
      fun p ↦ (Submodule.mem_orthogonal _ y).mp hy _ (Submodule.subset_span ⟨p, rfl⟩)
    have hre0 : RCLike.re ⟪y, R₀ y⟫_ℂ = 0 := by
      have hsum := hasSum_wrBranchAtom_norm_inner_sq_of_wrLimit_eq_zero hR₀ hP hTr hlim y
      have hzero :
          HasSum (fun p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω ↦
            ‖⟪wrBranchAtom R₀ P ω p, y⟫_ℂ‖ ^ 2) 0 := by
        simp [horth]
      exact (hsum.unique hzero)
    have hsq : ‖R₀.posSqrt y‖ ^ 2 = 0 := by
      rw [ContinuousLinearMap.norm_posSqrt_apply_sq hR₀, inner_re_symm, hre0]
    have hps : R₀.posSqrt y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [← ContinuousLinearMap.posSqrt_posSqrt_apply hR₀ y, hps, map_zero]

end Deterministic

section Subspace

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {m : ℕ}

private lemma starProjection_nonneg (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    0 ≤ K.starProjection :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.IsPositive.of_isStarProjection (by simp))

/-- For any orthogonally complemented subspace `K`, `wrInitialSupport K.starProjection = K`. -/
theorem wrInitialSupport_starProjection_eq (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    wrInitialSupport K.starProjection = K := by
  rw [wrInitialSupport_eq_ker_orthogonal (starProjection_nonneg K), Submodule.ker_starProjection,
    Submodule.orthogonal_orthogonal]

/-- Every branch atom associated with `R₀ = K.starProjection` lies in `K`. -/
theorem wrBranchAtom_mem_of_starProjection {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {P : Fin m → (H →L[ℂ] H)} (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp K.starProjection) (ω : ℕ → Fin m)
    (p : Σ k : ℕ, wrAtomIndex K.starProjection P (k + 1) ω) :
    wrBranchAtom K.starProjection P ω p ∈ K :=
  (SetLike.ext_iff.mp (wrInitialSupport_starProjection_eq K) _).mp
    (wrBranchAtom_mem_wrInitialSupport (starProjection_nonneg K) hP hTr ω p)

/-- Branch spectral atoms viewed inside the genuine Hilbert subspace `↥K` when
`R₀ = K.starProjection`. -/
noncomputable def wrSubspaceBranchAtom (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {P : Fin m → (H →L[ℂ] H)} (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp K.starProjection) (ω : ℕ → Fin m)
    (p : Σ k : ℕ, wrAtomIndex K.starProjection P (k + 1) ω) : ↥K :=
  ⟨wrBranchAtom K.starProjection P ω p, wrBranchAtom_mem_of_starProjection hP hTr ω p⟩

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrSubspaceBranchAtom`. -/
theorem wrSubspaceBranchAtom_def (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {P : Fin m → (H →L[ℂ] H)} (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp K.starProjection) (ω : ℕ → Fin m)
    (p : Σ k : ℕ, wrAtomIndex K.starProjection P (k + 1) ω) :
    wrSubspaceBranchAtom K hP hTr ω p =
      ⟨wrBranchAtom K.starProjection P ω p, wrBranchAtom_mem_of_starProjection hP hTr ω p⟩ := rfl

/-- Coercion of `wrSubspaceBranchAtom K hP hTr ω p` back to `H`. -/
@[simp, grind =]
theorem coe_wrSubspaceBranchAtom (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {P : Fin m → (H →L[ℂ] H)} (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp K.starProjection) (ω : ℕ → Fin m)
    (p : Σ k : ℕ, wrAtomIndex K.starProjection P (k + 1) ω) :
    (wrSubspaceBranchAtom K hP hTr ω p : H) = wrBranchAtom K.starProjection P ω p := rfl

/-- Subspace Parseval identity `HasSum (fun p ↦ ‖⟪x, φ_p⟫‖ ^ 2) (‖x‖ ^ 2)` for all `x ∈ K`
when `R₀ = K.starProjection` and `wrLimit K.starProjection P ω = 0`. -/
theorem hasSum_norm_inner_wrBranchAtom_sq_eq_norm_sq_of_mem
    {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {P : Fin m → (H →L[ℂ] H)} (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp K.starProjection) {ω : ℕ → Fin m}
    (hlim : wrLimit K.starProjection P ω = 0) :
    ∀ x ∈ K,
      HasSum (fun p : Σ k : ℕ, wrAtomIndex K.starProjection P (k + 1) ω ↦
        ‖⟪x, wrBranchAtom K.starProjection P ω p⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  intro x hx
  have hsum := hasSum_norm_inner_wrBranchAtom_sq_of_wrLimit_eq_zero
    (starProjection_nonneg K) hP hTr hlim x
  rwa [K.starProjection_eq_self_iff.mpr hx, ← norm_sq_eq_re_inner (𝕜 := ℂ) x] at hsum

/-- When `R₀ = K.starProjection` and `wrLimit K.starProjection P ω = 0`, the restricted atom
family `wrSubspaceBranchAtom K hP hTr ω` is a Parseval frame for `↥K`. -/
theorem isParsevalFrame_wrSubspaceBranchAtom_of_wrLimit_eq_zero
    {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {P : Fin m → (H →L[ℂ] H)} (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp K.starProjection) {ω : ℕ → Fin m}
    (hlim : wrLimit K.starProjection P ω = 0) :
    IsParsevalFrame ℂ (wrSubspaceBranchAtom K hP hTr ω) := by
  refine isParsevalFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨one_pos, le_rfl, fun x ↦ ?_⟩)
  have hsum :
      HasSum (fun p : Σ k : ℕ, wrAtomIndex K.starProjection P (k + 1) ω ↦
        ‖⟪wrSubspaceBranchAtom K hP hTr ω p, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    have hmem := hasSum_norm_inner_wrBranchAtom_sq_eq_norm_sq_of_mem hP hTr hlim (x : H) x.2
    refine hmem.congr_fun fun p ↦ ?_
    rw [norm_inner_symm, Submodule.coe_inner, coe_wrSubspaceBranchAtom]
  refine ⟨hsum.summable, ?_, ?_⟩
  · rw [hsum.tsum_eq, one_mul]
  · rw [hsum.tsum_eq, one_mul]

end Subspace

section Probabilistic

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {m : ℕ}

private lemma exists_measurable_fullMeasure_wrLimit_eq_zero {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} {q : Fin m → ℝ} {α : ℝ} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀) (hLeak : HasLeakage R₀ P α)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∃ Ω₀ : Set (ℕ → Fin m),
      MeasurableSet Ω₀ ∧
      wrTraceMeasure R₀ P q hP hq_nonneg hq_sum Ω₀ = 1 ∧
      ∀ ω ∈ Ω₀, wrLimit R₀ P ω = 0 := by
  let μ := wrTraceMeasure R₀ P q hP hq_nonneg hq_sum
  have hae : ∀ᵐ ω ∂μ, wrLimit R₀ P ω = 0 := by
    filter_upwards [ae_wrLimit_eq_zero_wrTraceMeasure hR₀ hP ((isTraceClassOp_iff R₀).mp hTr)
      hLeak hq_nonneg hq_sum] with ω ⟨_, hlim⟩
    exact hlim
  have hnull : μ {ω | wrLimit R₀ P ω ≠ 0} = 0 := ae_iff.mp hae
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  refine ⟨Nᶜ, hN_meas.compl, ?_, fun ω hω ↦ by_contra fun hne ↦ hω (hN_sub hne)⟩
  rw [measure_compl hN_meas (measure_ne_top μ N), hN_zero, measure_univ, tsub_zero]

/-- **Global random WR Parseval-type frame theorem (explicit leakage parameter)**: under uniform
leakage `HasLeakage R₀ P α` and `IsTraceClassOp R₀`, there is a measurable `ν^tr`-full-measure set
`Ω₀` on which `wrBranchAtom R₀ P ω` is countable, gives SOT and monotone quadratic-form
reconstruction of `R₀`, forms an `‖R₀‖`-Bessel family with frame operator `R₀`, and has closed
linear span equal to `wrInitialSupport R₀`. -/
theorem thm_7_3_trace_parseval_frame_of_hasLeakage {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} {q : Fin m → ℝ} {α : ℝ} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀) (hLeak : HasLeakage R₀ P α)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∃ Ω₀ : Set (ℕ → Fin m),
      MeasurableSet Ω₀ ∧
      wrTraceMeasure R₀ P q hP hq_nonneg hq_sum Ω₀ = 1 ∧
      ∀ ω ∈ Ω₀,
        Countable (Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω) ∧
        (∀ x : H, HasSum (fun k ↦ wrBranchDissipated R₀ P ω (k + 1) x) (R₀ x)) ∧
        (∀ x : H,
          HasSum (fun k ↦ RCLike.re ⟪x, wrBranchDissipated R₀ P ω (k + 1) x⟫_ℂ)
            (RCLike.re ⟪x, R₀ x⟫_ℂ) ∧
          RCLike.re ⟪x, R₀ x⟫_ℂ =
            ∑' k : ℕ, ∑' r : wrAtomIndex R₀ P (k + 1) ω,
              ‖⟪x, wrAtom R₀ P (k + 1) ω r⟫_ℂ‖ ^ 2 ∧
          HasSum (fun p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω ↦
            ‖⟪x, wrBranchAtom R₀ P ω p⟫_ℂ‖ ^ 2) (RCLike.re ⟪x, R₀ x⟫_ℂ)) ∧
        (∃ hf : IsBesselFamily ℂ (wrBranchAtom R₀ P ω) ‖R₀‖, hf.frameCLM = R₀) ∧
        (Submodule.span ℂ (Set.range (wrBranchAtom R₀ P ω))).topologicalClosure =
          wrInitialSupport R₀ := by
  obtain ⟨Ω₀, hΩ₀_meas, hΩ₀_prob, hΩ₀_lim⟩ :=
    exists_measurable_fullMeasure_wrLimit_eq_zero hR₀ hP hTr hLeak hq_nonneg hq_sum
  refine ⟨Ω₀, hΩ₀_meas, hΩ₀_prob, fun ω hω ↦ ?_⟩
  have hlim := hΩ₀_lim ω hω
  refine ⟨inferInstance,
    hasSum_wrBranchDissipated_succ_sot_of_wrLimit_eq_zero hR₀ hP hlim,
    fun x ↦ ⟨hasSum_re_inner_wrBranchDissipated_of_wrLimit_eq_zero hR₀ hP hlim x,
      re_inner_eq_tsum_tsum_norm_inner_wrAtom_sq_of_wrLimit_eq_zero hR₀ hP hTr hlim x,
      hasSum_norm_inner_wrBranchAtom_sq_of_wrLimit_eq_zero hR₀ hP hTr hlim x⟩,
    ⟨isBesselFamily_wrBranchAtom_of_wrLimit_eq_zero hR₀ hP hTr hlim,
      frameCLM_wrBranchAtom_eq_of_wrLimit_eq_zero hR₀ hP hTr hlim⟩,
    topologicalClosure_span_range_wrBranchAtom_eq_of_wrLimit_eq_zero hR₀ hP hTr hlim⟩

/-- **Global random WR Parseval-type frame theorem**: assuming uniform leakage
`∃ α, HasLeakage R₀ P α` and `IsTraceClassOp R₀`, there exists a measurable `ν^tr`-full-measure
set `Ω₀` on which every branch `ω ∈ Ω₀` yields a countable atomic Bessel family with frame
operator `R₀`, SOT and monotone quadratic-form reconstruction, and closed span
`wrInitialSupport R₀`. -/
theorem thm_7_3_trace_parseval_frame {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) (hLeak : ∃ α, HasLeakage R₀ P α)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∃ Ω₀ : Set (ℕ → Fin m),
      MeasurableSet Ω₀ ∧
      wrTraceMeasure R₀ P q hP hq_nonneg hq_sum Ω₀ = 1 ∧
      ∀ ω ∈ Ω₀,
        Countable (Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω) ∧
        (∀ x : H, HasSum (fun k ↦ wrBranchDissipated R₀ P ω (k + 1) x) (R₀ x)) ∧
        (∀ x : H,
          HasSum (fun k ↦ RCLike.re ⟪x, wrBranchDissipated R₀ P ω (k + 1) x⟫_ℂ)
            (RCLike.re ⟪x, R₀ x⟫_ℂ) ∧
          RCLike.re ⟪x, R₀ x⟫_ℂ =
            ∑' k : ℕ, ∑' r : wrAtomIndex R₀ P (k + 1) ω,
              ‖⟪x, wrAtom R₀ P (k + 1) ω r⟫_ℂ‖ ^ 2 ∧
          HasSum (fun p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω ↦
            ‖⟪x, wrBranchAtom R₀ P ω p⟫_ℂ‖ ^ 2) (RCLike.re ⟪x, R₀ x⟫_ℂ)) ∧
        (∃ hf : IsBesselFamily ℂ (wrBranchAtom R₀ P ω) ‖R₀‖, hf.frameCLM = R₀) ∧
        (Submodule.span ℂ (Set.range (wrBranchAtom R₀ P ω))).topologicalClosure =
          wrInitialSupport R₀ := by
  obtain ⟨α, hα⟩ := hLeak
  exact thm_7_3_trace_parseval_frame_of_hasLeakage hR₀ hP hTr hα hq_nonneg hq_sum

/-- **Subspace Parseval frame specialization**: when `R₀ = K.starProjection` is trace class and
`P` satisfies uniform leakage on `K`, on a measurable `ν^tr`-full-measure set `Ω₀` the branch
atoms restrict to a genuine `IsParsevalFrame ℂ` on `↥K`. -/
theorem thm_7_3_parseval_frame_subspace {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {P : Fin m → (H →L[ℂ] H)} {q : Fin m → ℝ} (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp K.starProjection) (hLeak : ∃ α, HasLeakage K.starProjection P α)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∃ Ω₀ : Set (ℕ → Fin m),
      MeasurableSet Ω₀ ∧
      wrTraceMeasure K.starProjection P q hP hq_nonneg hq_sum Ω₀ = 1 ∧
      ∀ ω ∈ Ω₀,
        IsParsevalFrame ℂ (wrSubspaceBranchAtom K hP hTr ω) ∧
        ∀ x ∈ K,
          ∑' p : Σ k : ℕ, wrAtomIndex K.starProjection P (k + 1) ω,
            ‖⟪x, wrBranchAtom K.starProjection P ω p⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
  obtain ⟨α, hα⟩ := hLeak
  obtain ⟨Ω₀, hΩ₀_meas, hΩ₀_prob, hΩ₀_lim⟩ :=
    exists_measurable_fullMeasure_wrLimit_eq_zero (starProjection_nonneg K) hP hTr hα
      hq_nonneg hq_sum
  refine ⟨Ω₀, hΩ₀_meas, hΩ₀_prob, fun ω hω ↦ ?_⟩
  have hlim := hΩ₀_lim ω hω
  exact ⟨isParsevalFrame_wrSubspaceBranchAtom_of_wrLimit_eq_zero hP hTr hlim,
    fun x hx ↦ (hasSum_norm_inner_wrBranchAtom_sq_eq_norm_sq_of_mem hP hTr hlim x hx).tsum_eq⟩

end Probabilistic

section Witnesses

private theorem isTraceClassOp_of_fin {d : ℕ} {T : EuclideanSpace ℂ (Fin d) →L[ℂ]
    EuclideanSpace ℂ (Fin d)} (hT : 0 ≤ T) : IsTraceClassOp T := by
  rw [isTraceClassOp_iff]
  let b : HilbertBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis
  exact ((ContinuousLinearMap.nonneg_iff_isPositive.mp
    hT).summable_re_inner_iff_mem_traceClass b).mp Summable.of_finite

private theorem measure_inter_eq_one_of_eq_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s t : Set α}
    (hs_meas : MeasurableSet s) (ht_meas : MeasurableSet t) (hs : μ s = 1) (ht : μ t = 1) :
    μ (s ∩ t) = 1 := by
  have hs0 : μ sᶜ = 0 := (prob_compl_eq_zero_iff hs_meas).mpr hs
  have ht0 : μ tᶜ = 0 := (prob_compl_eq_zero_iff ht_meas).mpr ht
  have hunion : μ (sᶜ ∪ tᶜ) = 0 := measure_union_null hs0 ht0
  rw [← Set.compl_inter] at hunion
  exact (prob_compl_eq_zero_iff (hs_meas.inter ht_meas)).mp hunion

/-- **Non-commuting proper-subspace witness on `EuclideanSpace ℂ (Fin 3)`**: with non-commuting
rank-one projections onto `span {e₀}` and `span {e₀ + e₁}` plus `span {e₂}`, and
`R₀ = (span {e₀, e₁}).starProjection`, uniform leakage holds with `α = 1 / 4` and both the
operator-level frame theorem and the subspace Parseval frame theorem hold on a full-measure set. -/
theorem exists_wrTraceParsevalFrame_noncommuting_finThree_witness :
    ∃ (K : Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
      (P : Fin 3 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)))
      (q : Fin 3 → ℝ)
      (hP : ∀ j, IsStarProjection (P j))
      (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
      (hTr : IsTraceClassOp K.starProjection),
      K ≠ ⊥ ∧ K ≠ ⊤ ∧
      P 0 ∘L P 1 ≠ P 1 ∘L P 0 ∧
      P 2 ≠ 0 ∧
      HasLeakage K.starProjection P (1 / 4) ∧
      ∃ Ω₀ : Set (ℕ → Fin 3),
        MeasurableSet Ω₀ ∧
        wrTraceMeasure K.starProjection P q hP hq_nonneg hq_sum Ω₀ = 1 ∧
        ∀ ω ∈ Ω₀,
          (∃ hf : IsBesselFamily ℂ (wrBranchAtom K.starProjection P ω) ‖K.starProjection‖,
            hf.frameCLM = K.starProjection) ∧
          IsParsevalFrame ℂ (wrSubspaceBranchAtom K hP hTr ω) ∧
          ∀ x ∈ K,
            ∑' p : Σ k : ℕ, wrAtomIndex K.starProjection P (k + 1) ω,
              ‖⟪x, wrBranchAtom K.starProjection P ω p⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ {e₀, e₁}
  let U₀ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ {e₀}
  let U₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ {e₀ + e₁}
  let U₂ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ {e₂}
  let P : Fin 3 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :=
    Fin.cons U₀.starProjection (Fin.cons U₁.starProjection (Fin.cons U₂.starProjection finZeroElim))
  have hP : ∀ j, IsStarProjection (P j) := fun j ↦ by
    fin_cases j <;> simp [P]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
  have he01_inner : ⟪e₀, e₁⟫_ℂ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he10_inner : ⟪e₁, e₀⟫_ℂ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he20_inner : ⟪e₂, e₀⟫_ℂ = 0 := by
    simp [e₀, e₂, EuclideanSpace.inner_single_left]
  have he21_inner : ⟪e₂, e₁⟫_ℂ = 0 := by
    simp [e₁, e₂, EuclideanSpace.inner_single_left]
  have hnorm_sum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e₀ e₁ he01_inner
    rw [he₀_norm, he₁_norm, ← sq] at h
    linarith
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    have he0_mem : e₀ ∈ K := Submodule.subset_span (by simp)
    rw [hbot, Submodule.mem_bot] at he0_mem
    have hn := he₀_norm
    rw [he0_mem, norm_zero] at hn
    norm_num at hn
  have he2_orth : e₂ ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
      rw [inner_add_left, ha, hb, add_zero]) (fun c a _ ha ↦ by
      rw [inner_smul_left, ha, mul_zero]) hv
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz1
    · exact inner_eq_zero_symm.mpr he20_inner
    · rw [Set.mem_singleton_iff.mp hz1]
      exact inner_eq_zero_symm.mpr he21_inner
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have he2_mem : e₂ ∈ K := by rw [htop]; trivial
    have hzero : ⟪e₂, e₂⟫_ℂ = 0 := he2_orth e₂ he2_mem
    have hsq : ‖e₂‖ ^ 2 = 0 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) e₂, hzero, map_zero]
    rw [he₂_norm] at hsq
    norm_num at hsq
  have hP0_e1 : P 0 e₁ = 0 := by
    change U₀.starProjection e₁ = 0
    rw [Submodule.starProjection_unit_singleton ℂ he₀_norm e₁, he01_inner, zero_smul]
  have hP1_e1 : P 1 e₁ = (1 / 2 : ℂ) • (e₀ + e₁) := by
    change U₁.starProjection e₁ = (1 / 2 : ℂ) • (e₀ + e₁)
    rw [Submodule.starProjection_singleton ℂ e₁, inner_add_left, he01_inner, zero_add,
      inner_self_eq_norm_sq_to_K, he₁_norm, hnorm_sum_sq]
    norm_num
  have hnoncomm : P 0 ∘L P 1 ≠ P 1 ∘L P 0 := by
    intro hcomm
    have hval := congrArg (fun T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) ↦
      (T e₁) 0) hcomm
    have hlhs : ((P 0 ∘L P 1) e₁) 0 = 1 / 2 := by
      rw [ContinuousLinearMap.comp_apply, hP1_e1, map_smul]
      change ((1 / 2 : ℂ) • U₀.starProjection (e₀ + e₁)) 0 = 1 / 2
      rw [Submodule.starProjection_unit_singleton ℂ he₀_norm, inner_add_right,
        inner_self_eq_norm_sq_to_K, he₀_norm, he01_inner]
      simp [e₀]
    have hrhs : ((P 1 ∘L P 0) e₁) 0 = 0 := by
      rw [ContinuousLinearMap.comp_apply, hP0_e1, map_zero]
      simp
    rw [hlhs, hrhs] at hval
    norm_num at hval
  have hP2_ne : P 2 ≠ 0 := by
    intro h0
    have hval := congr($h0 e₂)
    have hp2 : P 2 e₂ = e₂ := by
      change U₂.starProjection e₂ = e₂
      exact U₂.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton e₂))
    rw [hp2, zero_apply] at hval
    have hn := he₂_norm
    rw [hval, norm_zero] at hn
    norm_num at hn
  have hTr : IsTraceClassOp K.starProjection := isTraceClassOp_of_fin (starProjection_nonneg K)
  have hleak : HasLeakage K.starProjection P (1 / 4) := by
    rw [hasLeakage_iff_sum_norm_sq hP (1 / 4)]
    refine ⟨by norm_num, fun v hv ↦ ?_⟩
    rw [wrInitialSupport_starProjection_eq K] at hv
    have hv2 : v 2 = 0 := by
      have hinner : ⟪e₂, v⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp ((Submodule.mem_orthogonal K e₂).mp he2_orth v hv)
      simpa [e₂, EuclideanSpace.inner_single_left] using hinner
    have hv_norm : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hv2, norm_zero, zero_pow two_ne_zero,
        add_zero]
    have hP0_norm : ‖P 0 v‖ ^ 2 = ‖v 0‖ ^ 2 := by
      change ‖U₀.starProjection v‖ ^ 2 = ‖v 0‖ ^ 2
      rw [Submodule.starProjection_unit_singleton ℂ he₀_norm v, norm_smul, he₀_norm, mul_one]
      congr 2
      simp [e₀, EuclideanSpace.inner_single_left]
    have hP1_norm : ‖P 1 v‖ ^ 2 = (1 / 2 : ℝ) * ‖v 0 + v 1‖ ^ 2 := by
      change ‖U₁.starProjection v‖ ^ 2 = (1 / 2 : ℝ) * ‖v 0 + v 1‖ ^ 2
      rw [Submodule.starProjection_singleton ℂ v, hnorm_sum_sq, norm_smul, mul_pow, norm_div,
        RCLike.norm_ofReal, abs_of_nonneg (by norm_num)]
      have hinner_v : ⟪e₀ + e₁, v⟫_ℂ = v 0 + v 1 := by
        rw [inner_add_left]
        simp [e₀, e₁, EuclideanSpace.inner_single_left]
      rw [hinner_v, hnorm_sum_sq]
      ring
    have hP2_norm : ‖P 2 v‖ ^ 2 = 0 := by
      change ‖U₂.starProjection v‖ ^ 2 = 0
      rw [Submodule.starProjection_unit_singleton ℂ he₂_norm v]
      have hinner2 : ⟪e₂, v⟫_ℂ = 0 := by simpa [e₂, EuclideanSpace.inner_single_left] using hv2
      rw [hinner2, zero_smul, norm_zero, zero_pow two_ne_zero]
    have hcomb : ‖v 0 + (1 / 2 : ℂ) * v 1‖ ^ 2 + (1 / 4 : ℝ) * ‖v 0‖ ^ 2 =
        ‖v 0‖ ^ 2 + (1 / 2 : ℝ) * ‖v 0 + v 1‖ ^ 2 -
          (1 / 4 : ℝ) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul]
      norm_num [Complex.normSq_ofNat]
      ring
    have hnonneg : 0 ≤ ‖v 0 + (1 / 2 : ℂ) * v 1‖ ^ 2 + (1 / 4 : ℝ) * ‖v 0‖ ^ 2 := by positivity
    rw [Fin.sum_univ_three, hP0_norm, hP1_norm, hP2_norm, hv_norm]
    exact ⟨by linarith, by
      have hcs : ‖v 0 + v 1‖ ^ 2 ≤ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
        have hpara : ‖v 0 + v 1‖ ^ 2 + ‖v 0 - v 1‖ ^ 2 = 2 * ‖v 0‖ ^ 2 + 2 * ‖v 1‖ ^ 2 := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]
          ring
        linarith [sq_nonneg ‖v 0 - v 1‖]
      nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]⟩
  let q : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hq_nonneg : ∀ j, 0 ≤ q j := fun _ ↦ by norm_num [q]
  have hq_sum : ∑ j, q j = 1 := by norm_num [q, Fin.sum_univ_three]
  obtain ⟨Ω₁, hΩ₁_meas, hΩ₁_prob, hΩ₁_prop⟩ :=
    thm_7_3_trace_parseval_frame (starProjection_nonneg K) hP hTr ⟨1 / 4, hleak⟩ hq_nonneg hq_sum
  obtain ⟨Ω₂, hΩ₂_meas, hΩ₂_prob, hΩ₂_prop⟩ :=
    thm_7_3_parseval_frame_subspace hP hTr ⟨1 / 4, hleak⟩ hq_nonneg hq_sum
  refine ⟨K, P, q, hP, hq_nonneg, hq_sum, hTr, hK_ne_bot, hK_ne_top, hnoncomm, hP2_ne, hleak,
    Ω₁ ∩ Ω₂, hΩ₁_meas.inter hΩ₂_meas,
    measure_inter_eq_one_of_eq_one _ hΩ₁_meas hΩ₂_meas hΩ₁_prob hΩ₂_prob, fun ω ⟨hω₁, hω₂⟩ ↦ ?_⟩
  exact ⟨(hΩ₁_prop ω hω₁).2.2.2.1, (hΩ₂_prop ω hω₂).1, (hΩ₂_prop ω hω₂).2⟩

private theorem geomHalfNNSeq_antitone : Antitone (fun n : ℕ ↦ (2⁻¹ : ℝ≥0) ^ n) :=
  fun _ _ h ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) h

/-- **Infinite-dimensional non-vacuity witness on `ℓ²(ℕ, ℂ)`**: for the injective geometric
diagonal trace-class operator `D` (`D eₙ = 2⁻ⁿ eₙ`) and complementary projections `P 0, P 1`,
`wrInitialSupport D = ⊤` and there exists an infinite branch `ω` whose combined spectral atoms
form an `‖D‖`-Bessel family with frame operator `D` and dense span `⊤`. -/
theorem exists_wrTraceParsevalFrame_lp_witness :
    ∃ (D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))
      (P : Fin 2 → (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))),
      (∀ j, IsStarProjection (P j)) ∧
      0 ≤ D ∧ IsTraceClassOp D ∧ D ≠ 0 ∧ wrInitialSupport D = ⊤ ∧
      HasLeakage D P 1 ∧
      ∃ ω : ℕ → Fin 2,
        (∃ hf : IsBesselFamily ℂ (wrBranchAtom D P ω) ‖D‖, hf.frameCLM = D) ∧
        (Submodule.span ℂ (Set.range (wrBranchAtom D P ω))).topologicalClosure = ⊤ := by
  let d : ℓ^∞(ℕ, ℂ) := lp.ofAntitone ℂ geomHalfNNSeq_antitone
  let D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  let b : HilbertBasis ℕ ℂ ℓ^2(ℕ, ℂ) := default
  have hb_eq (n : ℕ) : b n = lp.single 2 n (1 : ℂ) := by
    dsimp only [b]
    rw [← HilbertBasis.repr_self b n]
    rfl
  have hD_isPos : D.IsPositive := lp.isPositive_diagonalCLM_ofAntitone geomHalfNNSeq_antitone
  have hD_pos : 0 ≤ D := ContinuousLinearMap.nonneg_iff_isPositive.mpr hD_isPos
  have hD_tc : IsTraceClassOp D := by
    rw [isTraceClassOp_iff, ← hD_isPos.summable_re_inner_iff_mem_traceClass b]
    have hdiag (n : ℕ) : RCLike.re ⟪b n, D (b n)⟫_ℂ = (2⁻¹ : ℝ) ^ n := by
      rw [hb_eq n]
      simp only [D, lp.diagonalCLM_single, mul_one, lp.inner_single_left, lp.single_apply,
        Pi.single_eq_same]
      have hd_eq : d n = (((2⁻¹ : ℝ) ^ n : ℝ) : ℂ) := by simp [d]
      rw [hd_eq, RCLike.inner_apply, map_one, mul_one]
      exact Complex.ofReal_re _
    simp_rw [hdiag]
    exact summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hD_ne : D ≠ 0 := by
    intro h0
    have hval := congr($h0 (b 0))
    rw [hb_eq 0, zero_apply] at hval
    simp only [D, lp.diagonalCLM_single, mul_one] at hval
    have hd0 : d 0 = 1 := by simp [d]
    rw [hd0] at hval
    have hcoord := congrArg (fun f : ℓ^2(ℕ, ℂ) ↦ (f : ℕ → ℂ) 0) hval
    simp at hcoord
  have hD_ker : D.ker = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    rw [Submodule.mem_bot]
    ext n
    have hxn := congrArg (fun f : ℓ^2(ℕ, ℂ) ↦ (f : ℕ → ℂ) n) hx
    simp only [D, lp.diagonalCLM_apply, lp.coeFn_zero, Pi.zero_apply] at hxn
    have hdn_ne : d n ≠ 0 := by
      have hd_eq : d n = (((2⁻¹ : ℝ) ^ n : ℝ) : ℂ) := by simp [d]
      rw [hd_eq]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    exact (mul_eq_zero.mp hxn).resolve_left hdn_ne
  have hsupp : wrInitialSupport D = ⊤ := by
    rw [wrInitialSupport_eq_ker_orthogonal hD_pos, hD_ker, Submodule.bot_orthogonal_eq_top]
  let U : Submodule ℂ ℓ^2(ℕ, ℂ) := Submodule.span ℂ {b 0}
  let P : Fin 2 → (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) :=
    Fin.cons U.starProjection (Fin.cons Uᗮ.starProjection finZeroElim)
  have hP : ∀ j, IsStarProjection (P j) := fun j ↦ by
    fin_cases j <;> simp [P]
  have hsum_proj : P 0 + P 1 = 1 := by
    ext x
    simp [P]
  have hleak : HasLeakage D P 1 := by
    rw [hasLeakage_iff]
    refine ⟨one_pos, fun v _ ↦ ?_⟩
    rw [Fin.sum_univ_two, one_mul, ← map_add, ← inner_add_right, ← add_apply,
      hsum_proj, one_apply_eq_self, inner_self_eq_norm_sq]
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hq_nonneg : ∀ j, 0 ≤ q j := fun _ ↦ by norm_num [q]
  have hq_sum : ∑ j, q j = 1 := by norm_num [q, Fin.sum_univ_two]
  obtain ⟨Ω₀, -, hΩ₀_prob, hΩ₀_prop⟩ :=
    thm_7_3_trace_parseval_frame hD_pos hP hD_tc ⟨1, hleak⟩ hq_nonneg hq_sum
  have hne_empty : Ω₀.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hΩ₀_prob
    exact zero_ne_one hΩ₀_prob
  obtain ⟨ω, hω⟩ := hne_empty
  refine ⟨D, P, hP, hD_pos, hD_tc, hD_ne, hsupp, hleak, ω, (hΩ₀_prop ω hω).2.2.2.1, ?_⟩
  rw [(hΩ₀_prop ω hω).2.2.2.2, hsupp]

/-- **Sharpness counterexample without `HasLeakage`**: on `EuclideanSpace ℂ (Fin 2)` with `R₀ = 1`
and `P = ![U.starProjection, U.starProjection]` where `U = span {e₀}`, all standing hypotheses hold
except `HasLeakage`, yet `wrLimit 1 P ω ≠ 0` for every branch `ω` and
`wrTraceMeasure 1 P q ... {ω | wrLimit 1 P ω = 0} = 0`. -/
theorem exists_not_wrLimit_eq_zero_without_leakage :
    ∃ (P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (hP : ∀ j, IsStarProjection (P j)),
      0 ≤ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      IsTraceClassOp (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      P 0 ≠ 0 ∧ P 1 ≠ 0 ∧
      (∀ α : ℝ, ¬ HasLeakage (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P α) ∧
      (∀ ω : ℕ → Fin 2,
        wrLimit (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P ω ≠ 0) ∧
      (∀ (q : Fin 2 → ℝ) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1),
        wrTraceMeasure (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          P q hP hq_nonneg hq_sum {ω | wrLimit 1 P ω = 0} = 0) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
  let P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    Fin.cons U.starProjection (Fin.cons U.starProjection finZeroElim)
  have hP : ∀ j, IsStarProjection (P j) := fun j ↦ by
    fin_cases j <;> simp [P]
  have hOne_pos : 0 ≤ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have hOne_tc :
      IsTraceClassOp (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    isTraceClassOp_of_fin hOne_pos
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he01_inner : ⟪e₀, e₁⟫_ℂ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hUe1 : U.starProjection e₁ = 0 := by
    rw [Submodule.starProjection_unit_singleton ℂ he₀_norm e₁, he01_inner, zero_smul]
  have hP0_ne : P 0 ≠ 0 := by
    intro h0
    have hval := congr($h0 e₀)
    have hp0 : P 0 e₀ = e₀ := by
      change U.starProjection e₀ = e₀
      exact U.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton e₀))
    rw [hp0, zero_apply] at hval
    have hn := he₀_norm
    rw [hval, norm_zero] at hn
    norm_num at hn
  have hP1_ne : P 1 ≠ 0 := by
    intro h1
    have hval := congr($h1 e₀)
    have hp1 : P 1 e₀ = e₀ := by
      change U.starProjection e₀ = e₀
      exact U.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton e₀))
    rw [hp1, zero_apply] at hval
    have hn := he₀_norm
    rw [hval, norm_zero] at hn
    norm_num at hn
  have hno_leak :
      ∀ α : ℝ, ¬ HasLeakage (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P α := by
    intro α hleak
    have he1_mem : e₁ ∈
        wrInitialSupport (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
      rw [wrInitialSupport_eq_ker_orthogonal hOne_pos, Submodule.mem_orthogonal]
      intro u hu
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, one_apply_eq_self] at hu
      rw [hu, inner_zero_left]
    have hbound := (hasLeakage_iff _ P α).mp hleak
    have hineq := hbound.2 e₁ he1_mem
    have hPj_e1 : ∀ j : Fin 2, P j e₁ = 0 := fun j ↦ by
      fin_cases j <;> exact hUe1
    simp only [Fin.sum_univ_two, hPj_e1, inner_zero_right, map_zero, add_zero, he₁_norm,
      one_pow, mul_one] at hineq
    linarith [hbound.1]
  have hres_succ : ∀ (ω : ℕ → Fin 2) (n : ℕ),
      wrBranchResidual (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P ω (n + 1) =
        1 - U.starProjection := by
    intro ω n
    have hQ : IsStarProjection U.starProjection := by simp
    have hQsub : IsStarProjection (1 - U.starProjection) := hQ.one_sub
    have hP_eq : ∀ j : Fin 2, P j = U.starProjection := fun j ↦ by
      fin_cases j <;> rfl
    induction n with
    | zero =>
      rw [wrBranchResidual_succ, wrBranchResidual_zero, hP_eq (ω 0), wrStep_def,
        ContinuousLinearMap.posSqrt_one]
      ext x
      simp
    | succ n ih =>
      rw [wrBranchResidual_succ, ih, hP_eq (ω (n + 1)), wrStep_def,
        ContinuousLinearMap.posSqrt_of_isStarProjection hQsub]
      change (1 - U.starProjection) * ((1 - U.starProjection) * (1 - U.starProjection)) =
        1 - U.starProjection
      rw [hQsub.isIdempotentElem.eq, hQsub.isIdempotentElem.eq]
  have hlim_ne : ∀ ω : ℕ → Fin 2,
      wrLimit (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P ω ≠ 0 := by
    intro ω h0
    have hsot : Tendsto (fun n : ℕ ↦ wrBranchResidual 1 P ω (n + 1) e₁) atTop
        (𝓝 (wrLimit 1 P ω e₁)) :=
      (tendsto_wrBranchResidual_sot hOne_pos hP ω e₁).comp (tendsto_add_atTop_nat 1)
    have hconst : (fun n : ℕ ↦ wrBranchResidual 1 P ω (n + 1) e₁) = fun _ ↦ e₁ := by
      ext n
      rw [hres_succ ω n, sub_apply, one_apply_eq_self, hUe1, sub_zero]
    rw [hconst, h0, zero_apply] at hsot
    have he1_zero : e₁ = 0 := tendsto_nhds_unique tendsto_const_nhds hsot
    have hn := he₁_norm
    rw [he1_zero, norm_zero] at hn
    norm_num at hn
  refine ⟨P, hP, hOne_pos, hOne_tc, hP0_ne, hP1_ne, hno_leak, hlim_ne, fun q hq_nonneg hq_sum ↦ ?_⟩
  have hemp : {ω : ℕ → Fin 2 | wrLimit 1 P ω = 0} = ∅ := by
    ext ω
    simp [hlim_ne ω]
  rw [hemp, measure_empty]

end Witnesses

end Papers.arxiv_2601_00349
