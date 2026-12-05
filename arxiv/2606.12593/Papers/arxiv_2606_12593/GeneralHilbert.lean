module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gholamreza Rahimlou, Vahid Sadri,
   "Generalized norm retrieval and generalized phase retrieval in Hilbert spaces",
   arXiv:2606.12593, https://arxiv.org/abs/2606.12593. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12593.Defs
public import PaperLib.Analysis.GeneralizedFrame.Operators
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.TFAE

/-!
# General Hilbert Space Theorems for g-Phase Retrieval and g-Norm Retrieval

Operator-invariance characterizations, orthogonal complement separation for partitions of the
index set, and non-orthogonal inner-product witnesses for generalized norm and phase retrieval in
Hilbert spaces and `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `isGNormRetrieval_of_forall_comp_unit`: if `{Λ_i ∘ U}` performs g-norm retrieval for every
  invertible `U ∈ (H →L[𝕜] H)ˣ`, then `Λ` performs g-norm retrieval.
- `exists_norm_eq_one_smul_of_forall_unit_norm_eq`: if `‖U x‖ = ‖U y‖` for every invertible
  `U ∈ (H →L[𝕜] H)ˣ` on a Hilbert space `H`, then `y = c • x` for some scalar `c` with `‖c‖ = 1`.
- `isGPhaseRetrieval_tfae`: three-way equivalence between g-phase retrieval of `Λ`, g-phase
  retrieval of `{Λ_i ∘ U}` for all `U ∈ (H →L[𝕜] H)ˣ`, and g-norm retrieval of `{Λ_i ∘ U}` for
  all `U ∈ (H →L[𝕜] H)ˣ`.
- `mem_orthogonal_span_iUnion_range_adjoint_iff`: characterization of `(span ⋃ i ∈ S, range Λ_i*)ᗮ`
  as `{x | ∀ i ∈ S, Λ_i x = 0}`.
- `isGNormRetrieval_orthogonal_span_adjoint`,
  `isGNormRetrieval_orthogonal_span_adjoint_euclidean`: orthogonal complement separation for any
  cover `I₁ ∪ I₂ = univ` under g-norm retrieval.
- `isTightGFrame_orthogonal_span_adjoint`,
  `isGFrame_comm_ringInverse_orthogonal_span_adjoint`: general Hilbert-space analogues for tight
  g-frames and g-frames commuting with `S_Λ⁻¹`.
- `exists_inner_adjoint_mul_ne_zero`, `exists_inner_adjoint_mul_ne_zero_euclidean`: existence of
  `i` and `h : K i` with `⟪Λ_i^* h, x⟫ * ⟪Λ_i^* h, y⟫ ≠ 0` for non-orthogonal `x, y`.

## Source correspondence

From `g-retrieval-new.tex` (`arXiv:2606.12593`):

- Section 2, Theorem `\label{th1}` (lines 168–173): `isGNormRetrieval_of_forall_comp_unit`.
- Section 2, Lemma `\label{lm1}` (lines 174–191):
  `exists_norm_eq_one_smul_of_forall_unit_norm_eq`.
- Section 2, Theorem 2.2 (lines 192–206): `isGPhaseRetrieval_tfae`.
- Section 2, Theorem `\label{th2}` and following general-Hilbert remarks (lines 207–228):
  `isGNormRetrieval_orthogonal_span_adjoint`,
  `isGNormRetrieval_orthogonal_span_adjoint_euclidean`,
  `isTightGFrame_orthogonal_span_adjoint`, and
  `isGFrame_comm_ringInverse_orthogonal_span_adjoint`.
- Section 2, Theorem `\label{th4}` (lines 229–237): `exists_inner_adjoint_mul_ne_zero` and
  `exists_inner_adjoint_mul_ne_zero_euclidean`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 2 discrepancies
addressed in `EuclideanStability.lean` and `Examples.lean`.
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2606_12593

section Invariance

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable {Λ : ∀ i : ι, H →L[𝕜] K i}

/-- If `{Λ_i ∘ U}_{i ∈ ι}` performs g-norm retrieval for every invertible bounded linear
operator `U : (H →L[𝕜] H)ˣ`, then `Λ` itself performs g-norm retrieval. -/
theorem isGNormRetrieval_of_forall_comp_unit
    (h : ∀ U : (H →L[𝕜] H)ˣ, IsGNormRetrieval (fun i ↦ (Λ i).comp (U : H →L[𝕜] H))) :
    IsGNormRetrieval Λ := by
  simpa using h 1

/-- If `‖U x‖ = ‖U y‖` for every invertible bounded linear operator `U : (H →L[𝕜] H)ˣ` on an
inner product space `H`, then `y = c • x` for some scalar `c : 𝕜` with `‖c‖ = 1`. -/
theorem exists_norm_eq_one_smul_of_forall_unit_norm_eq {x y : H}
    (h : ∀ U : (H →L[𝕜] H)ˣ, ‖(U : H →L[𝕜] H) x‖ = ‖(U : H →L[𝕜] H) y‖) :
    ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • x := by
  have hnorm_xy : ‖x‖ = ‖y‖ := by simpa using h 1
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := norm_eq_zero.mp (by simpa using hnorm_xy.symm)
    exact ⟨1, norm_one, by simp [hy]⟩
  · let W : Submodule 𝕜 H := Submodule.span 𝕜 {x}
    have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton x)
    let P : H →L[𝕜] H := W.starProjection
    have hPx : P x = x :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton x))
    have hP_idem : ∀ z : H, P (P z) = P z := fun z ↦
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem W z)
    let Uclm : H →L[𝕜] H :=
      ((1 / 2 : 𝕜) • ContinuousLinearMap.id 𝕜 H) + ((1 / 2 : 𝕜) • P)
    let Vclm : H →L[𝕜] H := ((2 : 𝕜) • ContinuousLinearMap.id 𝕜 H) - P
    have hUV : Uclm * Vclm = 1 := by
      ext z
      simp only [mul_apply_eq_comp, one_apply_eq_self,
        add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
        hP_idem, Uclm, Vclm]
      module
    have hVU : Vclm * Uclm = 1 := by
      ext z
      simp only [mul_apply_eq_comp, one_apply_eq_self,
        add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
        hP_idem, Uclm, Vclm]
      module
    let U : (H →L[𝕜] H)ˣ := ⟨Uclm, Vclm, hUV, hVU⟩
    have hUx : Uclm x = x := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, hPx, Uclm]
      module
    have hUy : Uclm y = P y + (1 / 2 : 𝕜) • (y - P y) := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, Uclm]
      module
    have hortho : ⟪P y, y - P y⟫_𝕜 = 0 := by
      have hmem : y - P y ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal y
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem W y) hmem
    have hy_split : y = P y + (y - P y) := (add_sub_cancel (P y) y).symm
    have hpyth_y : ‖y‖ ^ 2 = ‖P y‖ ^ 2 + ‖y - P y‖ ^ 2 := by
      conv_lhs => rw [hy_split]
      simpa only [sq] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P y) (y - P y) hortho
    have hpyth_Uy : ‖Uclm y‖ ^ 2 = ‖P y‖ ^ 2 + (1 / 4 : ℝ) * ‖y - P y‖ ^ 2 := by
      rw [hUy]
      have hortho' : ⟪P y, (1 / 2 : 𝕜) • (y - P y)⟫_𝕜 = 0 := by
        rw [inner_smul_right, hortho, mul_zero]
      have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hortho'
      simp only [← sq, norm_smul] at hpy
      have hhalf : ‖(1 / 2 : 𝕜)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hhalf] at hpy
      linarith
    have hUxy : ‖Uclm x‖ = ‖Uclm y‖ := h U
    have hsq_eq : ‖P y‖ ^ 2 + ‖y - P y‖ ^ 2 = ‖P y‖ ^ 2 + (1 / 4 : ℝ) * ‖y - P y‖ ^ 2 := by
      calc ‖P y‖ ^ 2 + ‖y - P y‖ ^ 2 = ‖y‖ ^ 2 := hpyth_y.symm
        _ = ‖x‖ ^ 2 := by rw [hnorm_xy]
        _ = ‖Uclm x‖ ^ 2 := by rw [hUx]
        _ = ‖Uclm y‖ ^ 2 := by rw [hUxy]
        _ = ‖P y‖ ^ 2 + (1 / 4 : ℝ) * ‖y - P y‖ ^ 2 := hpyth_Uy
    have hperp_zero : y - P y = 0 := by
      have hnorm_perp : ‖y - P y‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_perp)
    have hy_mem : y ∈ W := by
      rw [sub_eq_zero.mp hperp_zero]
      exact Submodule.starProjection_apply_mem W y
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy_mem
    refine ⟨c, ?_, hc.symm⟩
    have hmul : ‖c‖ * ‖x‖ = ‖x‖ := by
      calc ‖c‖ * ‖x‖ = ‖c • x‖ := (norm_smul c x).symm
        _ = ‖y‖ := by rw [hc]
        _ = ‖x‖ := hnorm_xy.symm
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (hmul.trans (one_mul ‖x‖).symm)

private lemma units_val_inv_val (U : (H →L[𝕜] H)ˣ) (z : H) :
    (U⁻¹).val (U.val z) = z := by
  calc (U⁻¹).val (U.val z) = ((U⁻¹ * U : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) z := rfl
    _ = (1 : H →L[𝕜] H) z := by rw [inv_mul_cancel, Units.val_one]
    _ = z := rfl

/-- Equivalence of generalized phase retrieval under invertible precomposition on an inner product
space `H`:
1. `Λ` performs g-phase retrieval;
2. `{Λ_i ∘ U}_{i ∈ ι}` performs g-phase retrieval for every `U : (H →L[𝕜] H)ˣ`;
3. `{Λ_i ∘ U}_{i ∈ ι}` performs g-norm retrieval for every `U : (H →L[𝕜] H)ˣ`. -/
theorem isGPhaseRetrieval_tfae (Λ : ∀ i : ι, H →L[𝕜] K i) :
    List.TFAE [
      IsGPhaseRetrieval Λ,
      ∀ U : (H →L[𝕜] H)ˣ, IsGPhaseRetrieval (fun i ↦ (Λ i).comp (U : H →L[𝕜] H)),
      ∀ U : (H →L[𝕜] H)ˣ, IsGNormRetrieval (fun i ↦ (Λ i).comp (U : H →L[𝕜] H))
    ] := by
  tfae_have 1 → 2 := by
    intro hΛ U
    rw [isGPhaseRetrieval_iff]
    intro x y hxy
    obtain ⟨c, hc, hUx⟩ :=
      isGPhaseRetrieval_iff.mp hΛ (U.val x) (U.val y) (fun i ↦ hxy i)
    refine ⟨c, hc, ?_⟩
    have hinv := congr_arg (fun z : H ↦ (U⁻¹).val z) hUx
    rw [map_smul, units_val_inv_val U x, units_val_inv_val U y] at hinv
    exact hinv
  tfae_have 2 → 3 := fun h U ↦ (h U).isGNormRetrieval
  tfae_have 3 → 1 := by
    intro h
    rw [isGPhaseRetrieval_iff]
    intro x y hxy
    have hU : ∀ U : (H →L[𝕜] H)ˣ, ‖U.val y‖ = ‖U.val x‖ := by
      intro U
      refine isGNormRetrieval_iff.mp (h U⁻¹) (U.val y) (U.val x) fun i ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, units_val_inv_val]
      exact (hxy i).symm
    exact exists_norm_eq_one_smul_of_forall_unit_norm_eq hU
  tfae_finish

end Invariance

section Orthogonality

/-- Characterization of the orthogonal complement of `span ⋃ i ∈ S, range (Λ i).adjoint` as the
joint kernel `{x : H | ∀ i ∈ S, Λ i x = 0}`. -/
theorem mem_orthogonal_span_iUnion_range_adjoint_iff
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
    [∀ i, CompleteSpace (K i)]
    (Λ : ∀ i : ι, H →L[𝕜] K i) (S : Set ι) (x : H) :
    x ∈ (Submodule.span 𝕜 (⋃ i ∈ S, Set.range (Λ i).adjoint))ᗮ ↔ ∀ i ∈ S, Λ i x = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h i hi ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [← inner_self_eq_zero (𝕜 := 𝕜)]
    have hmem : (Λ i).adjoint (Λ i x) ∈ Submodule.span 𝕜 (⋃ j ∈ S, Set.range (Λ j).adjoint) :=
      Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_range_self (Λ i x)⟩)
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact h _ hmem
  · refine Submodule.span_induction ?_ (inner_zero_left x)
      (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hz
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_range] at hw
    obtain ⟨i, hi, v, rfl⟩ := hw
    rw [ContinuousLinearMap.adjoint_inner_left, h i hi, inner_zero_right]

private lemma isOrtho_orthogonal_span_of_forall
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
    [∀ i, CompleteSpace (K i)]
    (Λ : ∀ i : ι, H →L[𝕜] K i) (I₁ I₂ : Set ι)
    (h : ∀ x y : H, (∀ i ∈ I₁, Λ i x = 0) → (∀ i ∈ I₂, Λ i y = 0) → ⟪x, y⟫_𝕜 = 0) :
    (Submodule.span 𝕜 (⋃ i ∈ I₁, Set.range (Λ i).adjoint))ᗮ ⟂
      (Submodule.span 𝕜 (⋃ i ∈ I₂, Set.range (Λ i).adjoint))ᗮ := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  exact h x y ((mem_orthogonal_span_iUnion_range_adjoint_iff Λ I₁ x).mp hx)
    ((mem_orthogonal_span_iUnion_range_adjoint_iff Λ I₂ y).mp hy)

/-- Orthogonal complement separation for real Hilbert spaces: if `Λ` performs g-norm retrieval
and `I₁ ∪ I₂ = univ`, then `(span ⋃ i ∈ I₁, range Λ_i*)ᗮ ⟂ (span ⋃ i ∈ I₂, range Λ_i*)ᗮ`. -/
theorem isGNormRetrieval_orthogonal_span_adjoint
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
    [∀ i, CompleteSpace (K i)]
    {Λ : ∀ i : ι, H →L[ℝ] K i} (hΛ : IsGNormRetrieval Λ)
    {I₁ I₂ : Set ι} (hcov : I₁ ∪ I₂ = Set.univ) :
    (Submodule.span ℝ (⋃ i ∈ I₁, Set.range (Λ i).adjoint))ᗮ ⟂
      (Submodule.span ℝ (⋃ i ∈ I₂, Set.range (Λ i).adjoint))ᗮ := by
  refine isOrtho_orthogonal_span_of_forall Λ I₁ I₂ fun x y hx0 hy0 ↦ ?_
  have hnorm_eq : ∀ i : ι, ‖Λ i (x + y)‖ = ‖Λ i (x - y)‖ := by
    intro i
    have hi : i ∈ I₁ ∪ I₂ := by rw [hcov]; exact Set.mem_univ i
    rcases hi with hi₁ | hi₂
    · simp [map_add, map_sub, hx0 i hi₁]
    · simp [map_add, map_sub, hy0 i hi₂]
  have hxy : ‖x + y‖ = ‖x - y‖ := isGNormRetrieval_iff.mp hΛ (x + y) (x - y) hnorm_eq
  have hsq : ‖x + y‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [hxy]
  rw [norm_add_sq_real, norm_sub_sq_real] at hsq
  linarith

/-- Specialization of `isGNormRetrieval_orthogonal_span_adjoint` to `EuclideanSpace ℝ (Fin n)`. -/
theorem isGNormRetrieval_orthogonal_span_adjoint_euclidean {n : ℕ} {ι : Type*}
    {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
    [∀ i, CompleteSpace (K i)]
    {Λ : ∀ i : ι, EuclideanSpace ℝ (Fin n) →L[ℝ] K i} (hΛ : IsGNormRetrieval Λ)
    {I₁ I₂ : Set ι} (hcov : I₁ ∪ I₂ = Set.univ) :
    (Submodule.span ℝ (⋃ i ∈ I₁, Set.range (Λ i).adjoint))ᗮ ⟂
      (Submodule.span ℝ (⋃ i ∈ I₂, Set.range (Λ i).adjoint))ᗮ :=
  isGNormRetrieval_orthogonal_span_adjoint hΛ hcov

/-- General Hilbert-space analogue of `isGNormRetrieval_orthogonal_span_adjoint` for tight
g-frames over any `RCLike` scalar field `𝕜`. -/
theorem isTightGFrame_orthogonal_span_adjoint
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
    [∀ i, CompleteSpace (K i)]
    {Λ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsTightGFrame Λ)
    {I₁ I₂ : Set ι} (hcov : I₁ ∪ I₂ = Set.univ) :
    (Submodule.span 𝕜 (⋃ i ∈ I₁, Set.range (Λ i).adjoint))ᗮ ⟂
      (Submodule.span 𝕜 (⋃ i ∈ I₂, Set.range (Λ i).adjoint))ᗮ := by
  obtain ⟨A, hA⟩ := isTightGFrame_iff.mp hΛ
  have hAA : IsGFrameWithBounds Λ A A := isTightGFrameWithBound_iff.mp hA
  refine isOrtho_orthogonal_span_of_forall Λ I₁ I₂ fun x y hx0 hy0 ↦ ?_
  have hsum_zero : HasSum (fun i : ι ↦ ⟪(Λ i).adjoint (Λ i x), y⟫_𝕜) 0 := by
    have hzero : (fun i : ι ↦ ⟪(Λ i).adjoint (Λ i x), y⟫_𝕜) = fun _ ↦ 0 := by
      ext i
      rw [ContinuousLinearMap.adjoint_inner_left]
      have hi : i ∈ I₁ ∪ I₂ := by rw [hcov]; exact Set.mem_univ i
      rcases hi with hi₁ | hi₂
      · simp [hx0 i hi₁]
      · simp [hy0 i hi₂]
    rw [hzero]
    exact hasSum_zero
  have hsum_frame : HasSum (fun i : ι ↦ ⟪(Λ i).adjoint (Λ i x), y⟫_𝕜) ⟪gFrameCLM Λ x, y⟫_𝕜 := by
    simpa [innerSL_apply_apply] using
      (((innerSL 𝕜).flip y).hasSum (hasSum_gFrameCLM hA.isGFrame.isGBessel x))
  have hframe_zero : ⟪gFrameCLM Λ x, y⟫_𝕜 = 0 := hsum_frame.unique hsum_zero
  have hS_eq : gFrameCLM Λ = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
    have hle₁ := hAA.smul_id_le_gFrameCLM
    have hle₂ := hAA.gFrameCLM_le_smul_id
    exact le_antisymm hle₂ hle₁
  rw [hS_eq, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left] at hframe_zero
  have hA_ne : starRingEnd 𝕜 (A : 𝕜) ≠ 0 := by
    rw [RCLike.conj_ofReal]
    exact RCLike.ofReal_ne_zero.mpr hAA.lower_pos.ne'
  exact (mul_eq_zero.mp hframe_zero).resolve_left hA_ne

/-- General Hilbert-space analogue of `isGNormRetrieval_orthogonal_span_adjoint` for a g-frame
`Λ` whose operators commute with `Ring.inverse (gFrameCLM Λ)`. -/
theorem isGFrame_comm_ringInverse_orthogonal_span_adjoint
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {Λ : ι → H →L[𝕜] H} (hΛ : IsGFrame Λ)
    (hcomm : ∀ i : ι,
      (Λ i).comp (Ring.inverse (gFrameCLM Λ)) = (Ring.inverse (gFrameCLM Λ)).comp (Λ i))
    {I₁ I₂ : Set ι} (hcov : I₁ ∪ I₂ = Set.univ) :
    (Submodule.span 𝕜 (⋃ i ∈ I₁, Set.range (Λ i).adjoint))ᗮ ⟂
      (Submodule.span 𝕜 (⋃ i ∈ I₂, Set.range (Λ i).adjoint))ᗮ := by
  refine isOrtho_orthogonal_span_of_forall Λ I₁ I₂ fun x y hx0 hy0 ↦ ?_
  have hsum_zero : HasSum (fun i : ι ↦ ⟪(Λ i).adjoint (canonicalDualGFrame Λ i x), y⟫_𝕜) 0 := by
    have hzero : (fun i : ι ↦ ⟪(Λ i).adjoint (canonicalDualGFrame Λ i x), y⟫_𝕜) = fun _ ↦ 0 := by
      ext i
      rw [ContinuousLinearMap.adjoint_inner_left, canonicalDualGFrame_apply]
      have hi : i ∈ I₁ ∪ I₂ := by rw [hcov]; exact Set.mem_univ i
      rcases hi with hi₁ | hi₂
      · have hcomm_x : Λ i (Ring.inverse (gFrameCLM Λ) x) = Ring.inverse (gFrameCLM Λ) (Λ i x) :=
          congr_arg (fun T : H →L[𝕜] H ↦ T x) (hcomm i)
        simp [hcomm_x, hx0 i hi₁]
      · simp [hy0 i hi₂]
    rw [hzero]
    exact hasSum_zero
  have hsum_dual :
      HasSum (fun i : ι ↦ ⟪(Λ i).adjoint (canonicalDualGFrame Λ i x), y⟫_𝕜) ⟪x, y⟫_𝕜 := by
    simpa [innerSL_apply_apply] using
      (((innerSL 𝕜).flip y).hasSum (hasSum_canonicalDualGFrame_right hΛ x))
  exact hsum_dual.unique hsum_zero

/-- Non-orthogonal witness theorem on real Hilbert spaces: if `Λ` performs g-norm retrieval and
`⟪x, y⟫_ℝ ≠ 0`, then there exist `i : ι` and `h : K i` such that
`⟪(Λ i).adjoint h, x⟫_ℝ * ⟪(Λ i).adjoint h, y⟫_ℝ ≠ 0`. -/
theorem exists_inner_adjoint_mul_ne_zero
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
    [∀ i, CompleteSpace (K i)]
    {Λ : ∀ i : ι, H →L[ℝ] K i} (hΛ : IsGNormRetrieval Λ)
    {x y : H} (hxy : ⟪x, y⟫_ℝ ≠ 0) :
    ∃ (i : ι) (h : K i), ⟪(Λ i).adjoint h, x⟫_ℝ * ⟪(Λ i).adjoint h, y⟫_ℝ ≠ 0 := by
  by_contra! hall
  let I₁ : Set ι := {i : ι | ∀ h : K i, ⟪(Λ i).adjoint h, x⟫_ℝ = 0}
  let I₂ : Set ι := {i : ι | ∀ h : K i, ⟪(Λ i).adjoint h, y⟫_ℝ = 0}
  have hcov : I₁ ∪ I₂ = Set.univ := by
    ext i
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, I₁, I₂]
    by_cases hi₁ : ∀ h : K i, ⟪(Λ i).adjoint h, x⟫_ℝ = 0
    · exact Or.inl hi₁
    · push Not at hi₁
      obtain ⟨h₀, hh₀x⟩ := hi₁
      refine Or.inr fun h ↦ ?_
      have hh₀y : ⟪(Λ i).adjoint h₀, y⟫_ℝ = 0 :=
        (mul_eq_zero.mp (hall i h₀)).resolve_left hh₀x
      by_cases hhx : ⟪(Λ i).adjoint h, x⟫_ℝ = 0
      · have hplus_x : ⟪(Λ i).adjoint (h₀ + h), x⟫_ℝ ≠ 0 := by
          rw [map_add, inner_add_left, hhx, add_zero]
          exact hh₀x
        have hplus_y : ⟪(Λ i).adjoint (h₀ + h), y⟫_ℝ = 0 :=
          (mul_eq_zero.mp (hall i (h₀ + h))).resolve_left hplus_x
        rw [map_add, inner_add_left, hh₀y, zero_add] at hplus_y
        exact hplus_y
      · exact (mul_eq_zero.mp (hall i h)).resolve_left hhx
  have hx_ortho : x ∈ (Submodule.span ℝ (⋃ i ∈ I₁, Set.range (Λ i).adjoint))ᗮ := by
    refine (mem_orthogonal_span_iUnion_range_adjoint_iff Λ I₁ x).mpr fun i hi ↦ ?_
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← ContinuousLinearMap.adjoint_inner_left]
    exact hi (Λ i x)
  have hy_ortho : y ∈ (Submodule.span ℝ (⋃ i ∈ I₂, Set.range (Λ i).adjoint))ᗮ := by
    refine (mem_orthogonal_span_iUnion_range_adjoint_iff Λ I₂ y).mpr fun i hi ↦ ?_
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← ContinuousLinearMap.adjoint_inner_left]
    exact hi (Λ i y)
  have hortho := isGNormRetrieval_orthogonal_span_adjoint hΛ hcov
  rw [Submodule.isOrtho_iff_inner_eq] at hortho
  exact hxy (hortho x hx_ortho y hy_ortho)

/-- Specialization of `exists_inner_adjoint_mul_ne_zero` to `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_inner_adjoint_mul_ne_zero_euclidean {n : ℕ} {ι : Type*}
    {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
    [∀ i, CompleteSpace (K i)]
    {Λ : ∀ i : ι, EuclideanSpace ℝ (Fin n) →L[ℝ] K i} (hΛ : IsGNormRetrieval Λ)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : ⟪x, y⟫_ℝ ≠ 0) :
    ∃ (i : ι) (h : K i), ⟪(Λ i).adjoint h, x⟫_ℝ * ⟪(Λ i).adjoint h, y⟫_ℝ ≠ 0 :=
  exists_inner_adjoint_mul_ne_zero hΛ hxy

end Orthogonality

end Papers.arxiv_2606_12593
