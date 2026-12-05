module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Tian, "Random Frame Decompositions from Weighted Residual Flows", arXiv:2601.00349
(2026-01-01), https://arxiv.org/abs/2601.00349. Original paper copyright (c) 2026 James Tian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2601_00349.SpectralAtoms
public import Papers.arxiv_2601_00349.UniformExtinction

import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Random WR Atomic Expansion for a Fixed State

This module formalizes Section 6.2 of James Tian, *Random Frame Decompositions from Weighted
Residual Flows* (`arXiv:2601.00349`), combining the spectral atom decomposition of the dissipated
operators `wrBranchDissipated` with the almost-sure energy extinction theorem for `wrEnergyMeasure`:

1. **Pathwise atomic scalar expansion at an extinct branch**: whenever
   `RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0`, the step-wise scalar dissipations
   `k ↦ wrScalarDiss R₀ P x ω (k + 1)` sum to `RCLike.re ⟪x, R₀ x⟫_ℂ`, the iterated double sum
   over `(k, r)` recovers `RCLike.re ⟪x, R₀ x⟫_ℂ`, and the combined branch atom family
   `wrBranchAtom R₀ P ω` satisfies unconditional `HasSum` identities over
   `Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω`.
2. **Almost-sure random WR Parseval expansion**: under uniform leakage
   `HasLeakage R₀ P α` and `IsTraceClassOp R₀`, for every state `x : H` there exists a measurable
   `wrEnergyMeasure R₀ P x q`-full-measure branch set `Ω_x` on which the countable branch atom
   family yields the full scalar Parseval-type expansion of `RCLike.re ⟪x, R₀ x⟫_ℂ` with all
   atoms in `wrInitialSupport R₀`, extending directly to arbitrary indexed families `x : ι → H`
   with a single state-independent atom family `wrBranchAtom R₀ P ω`.
3. **Intended-domain non-vacuity witness**:
   `Papers.arxiv_2601_00349.exists_wrAtomicExpansion_lp_witness`
   instantiates the theorem on `ℓ²(ℕ, ℂ)` with the geometric diagonal trace-class operator
   `D eₙ = 2⁻ⁿ eₙ`, complementary star projections, and `x = b 0 + (1 / 2 : ℂ) • b 1`
   (`0 < re ⟪x, D x⟫_ℂ = 9 / 8`).

## Main declarations

* `Papers.arxiv_2601_00349.hasSum_wrScalarDiss_succ_of_re_inner_wrLimit_eq_zero`,
  `Papers.arxiv_2601_00349.re_inner_eq_tsum_tsum_norm_inner_wrAtom_sq_of_ext`,
  `Papers.arxiv_2601_00349.hasSum_norm_inner_wrBranchAtom_sq_of_ext`,
  `Papers.arxiv_2601_00349.hasSum_wrBranchAtom_norm_inner_sq_of_ext`.
* `Papers.arxiv_2601_00349.thm_6_2_atomic_expansion`,
  `Papers.arxiv_2601_00349.thm_6_2_atomic_expansion_of_exists_leakage`,
  `Papers.arxiv_2601_00349.cor_6_3_family_atomic_expansion`.
* `Papers.arxiv_2601_00349.exists_wrAtomicExpansion_lp_witness`.

## Source correspondence

Corresponds to `wr-frame.tex` (`arXiv:2601.00349`), Section 6.2
(, lines 1199--1288):
* Pathwise atomic expansion along an extinct branch:
  `hasSum_wrScalarDiss_succ_of_re_inner_wrLimit_eq_zero`,
  `re_inner_eq_tsum_tsum_norm_inner_wrAtom_sq_of_ext`,
  `hasSum_norm_inner_wrBranchAtom_sq_of_ext`,
  `hasSum_wrBranchAtom_norm_inner_sq_of_ext`.
* Main fixed-state expansion (, lines 1205--1272):
  `thm_6_2_atomic_expansion`, `thm_6_2_atomic_expansion_of_exists_leakage`.
* Multi-state family observation (lines 1274--1287):
  `cor_6_3_family_atomic_expansion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_00349

open MeasureTheory
open scoped ENNReal InnerProduct InnerProductSpace NNReal lp

universe v

/-! ### 1. Pathwise Atomic Scalar Expansion at an Extinct Branch -/

section Pathwise

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {m : ℕ}

/-- Pathwise scalar dissipation expansion `HasSum (fun k ↦ A_{k+1}(ω)) (re ⟪x, R₀ x⟫)` along
any branch `ω` satisfying boundary extinction `re ⟪x, R_∞(ω) x⟫ = 0`. -/
theorem hasSum_wrScalarDiss_succ_of_re_inner_wrLimit_eq_zero {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    {x : H} {ω : ℕ → Fin m} (hlim : RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0) :
    HasSum (fun k ↦ wrScalarDiss R₀ P x ω (k + 1)) (RCLike.re ⟪x, R₀ x⟫_ℂ) := by
  have hsum := hasSum_wrScalarDiss hR₀ hP ω x
  rw [hlim, sub_zero, ← hasSum_nat_add_iff' 1, Finset.sum_range_one, wrScalarDiss_zero,
    sub_zero] at hsum
  exact hsum

/-- Iterated double-series atomic expansion
`re ⟪x, R₀ x⟫ = ∑' k, ∑' r, ‖⟪x, φ_{k+1, r}(ω)⟫‖ ^ 2` along any branch `ω` satisfying
`re ⟪x, R_∞(ω) x⟫ = 0`. -/
theorem re_inner_eq_tsum_tsum_norm_inner_wrAtom_sq_of_ext {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) {x : H} {ω : ℕ → Fin m}
    (hlim : RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0) :
    RCLike.re ⟪x, R₀ x⟫_ℂ =
      ∑' k : ℕ, ∑' r : wrAtomIndex R₀ P (k + 1) ω,
        ‖⟪x, wrAtom R₀ P (k + 1) ω r⟫_ℂ‖ ^ 2 := by
  have houter := (hasSum_wrScalarDiss_succ_of_re_inner_wrLimit_eq_zero hR₀ hP hlim).tsum_eq
  rw [← houter]
  exact tsum_congr fun k ↦ (tsum_norm_inner_wrAtom_sq hR₀ hP hTr (k + 1) ω x).symm

/-- Unconditional joint atomic Parseval-type sum for `‖⟪x, wrBranchAtom R₀ P ω p⟫‖ ^ 2` over
`Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω` along any branch `ω` satisfying `re ⟪x, R_∞(ω) x⟫ = 0`. -/
theorem hasSum_norm_inner_wrBranchAtom_sq_of_ext {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) {x : H} {ω : ℕ → Fin m}
    (hlim : RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0) :
    HasSum (fun p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω ↦
      ‖⟪x, wrBranchAtom R₀ P ω p⟫_ℂ‖ ^ 2) (RCLike.re ⟪x, R₀ x⟫_ℂ) := by
  let f : (Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω) → ℝ := fun p ↦
    ‖⟪x, wrBranchAtom R₀ P ω p⟫_ℂ‖ ^ 2
  have hnonneg : ∀ p, 0 ≤ f p := fun _ ↦ sq_nonneg _
  have hinner : ∀ k : ℕ, HasSum (fun r ↦ f ⟨k, r⟩) (wrScalarDiss R₀ P x ω (k + 1)) := by
    intro k
    simpa only [f, wrBranchAtom_def] using hasSum_norm_inner_wrAtom_sq hR₀ hP hTr (k + 1) ω x
  have hinner_sum : ∀ k : ℕ, Summable (fun r ↦ f ⟨k, r⟩) := fun k ↦ (hinner k).summable
  have houter : HasSum (fun k : ℕ ↦ ∑' r, f ⟨k, r⟩) (RCLike.re ⟪x, R₀ x⟫_ℂ) :=
    (hasSum_wrScalarDiss_succ_of_re_inner_wrLimit_eq_zero hR₀ hP hlim).congr_fun fun k ↦
      (hinner k).tsum_eq
  have hf_sum : Summable f := (summable_sigma_of_nonneg hnonneg).mpr ⟨hinner_sum, houter.summable⟩
  have htsum : ∑' p, f p = RCLike.re ⟪x, R₀ x⟫_ℂ := by
    rw [hf_sum.tsum_sigma' hinner_sum]
    exact houter.tsum_eq
  exact htsum ▸ hf_sum.hasSum

/-- Unconditional joint atomic Parseval-type sum in swapped inner-product form
`‖⟪wrBranchAtom R₀ P ω p, x⟫‖ ^ 2` along any branch `ω` satisfying `re ⟪x, R_∞(ω) x⟫ = 0`. -/
theorem hasSum_wrBranchAtom_norm_inner_sq_of_ext {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) {x : H} {ω : ℕ → Fin m}
    (hlim : RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0) :
    HasSum (fun p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω ↦
      ‖⟪wrBranchAtom R₀ P ω p, x⟫_ℂ‖ ^ 2) (RCLike.re ⟪x, R₀ x⟫_ℂ) := by
  refine (hasSum_norm_inner_wrBranchAtom_sq_of_ext hR₀ hP hTr hlim).congr_fun fun p ↦ ?_
  rw [norm_inner_symm]

end Pathwise

/-! ### 2. Almost-Sure Random WR Parseval Expansion and Multi-State Family Observation -/

section Probabilistic

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {m : ℕ}

/-- **Random WR Parseval expansion for a fixed state**: under uniform leakage `HasLeakage R₀ P α`
and `IsTraceClassOp R₀`, for every `x : H` there exists a measurable `ν_x`-full-measure set
`Ω_x` such that for every `ω ∈ Ω_x`, the combined branch atom family `wrBranchAtom R₀ P ω` is
countable, lies in `wrInitialSupport R₀`, and expands `re ⟪x, R₀ x⟫` both iteratively and
unconditionally. -/
theorem thm_6_2_atomic_expansion {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) (hLeak : HasLeakage R₀ P α) (x : H)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∃ Ω_x : Set (ℕ → Fin m),
      MeasurableSet Ω_x ∧
      wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum Ω_x = 1 ∧
      ∀ ω ∈ Ω_x,
        Countable (Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω) ∧
        HasSum (fun k ↦ wrScalarDiss R₀ P x ω (k + 1)) (RCLike.re ⟪x, R₀ x⟫_ℂ) ∧
        RCLike.re ⟪x, R₀ x⟫_ℂ = ∑' k : ℕ, wrScalarDiss R₀ P x ω (k + 1) ∧
        RCLike.re ⟪x, R₀ x⟫_ℂ =
          ∑' k : ℕ, ∑' r : wrAtomIndex R₀ P (k + 1) ω,
            ‖⟪x, wrAtom R₀ P (k + 1) ω r⟫_ℂ‖ ^ 2 ∧
        HasSum (fun p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω ↦
          ‖⟪x, wrBranchAtom R₀ P ω p⟫_ℂ‖ ^ 2) (RCLike.re ⟪x, R₀ x⟫_ℂ) ∧
        ∀ p, wrBranchAtom R₀ P ω p ∈ wrInitialSupport R₀ := by
  refine ⟨wrExtinctionEvent R₀ P x, measurableSet_wrExtinctionEvent hR₀ hP x,
    wrEnergyMeasure_wrExtinctionEvent_eq_one hR₀ hP hLeak x q hq_nonneg hq_sum,
    fun ω hω ↦ ?_⟩
  have hlim : RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0 :=
    (mem_wrExtinctionEvent_iff R₀ P x ω).mp hω
  have hscalar := hasSum_wrScalarDiss_succ_of_re_inner_wrLimit_eq_zero hR₀ hP hlim
  exact ⟨inferInstance,
    hscalar,
    hscalar.tsum_eq.symm,
    re_inner_eq_tsum_tsum_norm_inner_wrAtom_sq_of_ext hR₀ hP hTr hlim,
    hasSum_norm_inner_wrBranchAtom_sq_of_ext hR₀ hP hTr hlim,
    wrBranchAtom_mem_wrInitialSupport hR₀ hP hTr ω⟩

/-- **Random WR Parseval expansion for a fixed state (existential leakage)**: wrapper assuming
`∃ α, HasLeakage R₀ P α`. -/
theorem thm_6_2_atomic_expansion_of_exists_leakage {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) (hLeak : ∃ α, HasLeakage R₀ P α) (x : H)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∃ Ω_x : Set (ℕ → Fin m),
      MeasurableSet Ω_x ∧
      wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum Ω_x = 1 ∧
      ∀ ω ∈ Ω_x,
        Countable (Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω) ∧
        HasSum (fun k ↦ wrScalarDiss R₀ P x ω (k + 1)) (RCLike.re ⟪x, R₀ x⟫_ℂ) ∧
        RCLike.re ⟪x, R₀ x⟫_ℂ = ∑' k : ℕ, wrScalarDiss R₀ P x ω (k + 1) ∧
        RCLike.re ⟪x, R₀ x⟫_ℂ =
          ∑' k : ℕ, ∑' r : wrAtomIndex R₀ P (k + 1) ω,
            ‖⟪x, wrAtom R₀ P (k + 1) ω r⟫_ℂ‖ ^ 2 ∧
        HasSum (fun p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω ↦
          ‖⟪x, wrBranchAtom R₀ P ω p⟫_ℂ‖ ^ 2) (RCLike.re ⟪x, R₀ x⟫_ℂ) ∧
        ∀ p, wrBranchAtom R₀ P ω p ∈ wrInitialSupport R₀ := by
  obtain ⟨α, hα⟩ := hLeak
  exact thm_6_2_atomic_expansion hR₀ hP hTr hα x hq_nonneg hq_sum

/-- **Multi-state family atomic expansion**: for any indexed family of initial states `x : ι → H`,
each state `x i` has a measurable `wrEnergyMeasure R₀ P (x i) q`-full-measure branch set `Ωᵢ`
on which the single common branch atom family `wrBranchAtom R₀ P ω` satisfies the full
Parseval-type expansion for `x i`. -/
theorem cor_6_3_family_atomic_expansion {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} {ι : Type*} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hTr : IsTraceClassOp R₀) (hLeak : ∃ α, HasLeakage R₀ P α) (x : ι → H)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∀ i : ι,
      ∃ Ωᵢ : Set (ℕ → Fin m),
        MeasurableSet Ωᵢ ∧
        wrEnergyMeasure R₀ P (x i) q hP hq_nonneg hq_sum Ωᵢ = 1 ∧
        ∀ ω ∈ Ωᵢ,
          Countable (Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω) ∧
          HasSum (fun k ↦ wrScalarDiss R₀ P (x i) ω (k + 1))
            (RCLike.re ⟪x i, R₀ (x i)⟫_ℂ) ∧
          RCLike.re ⟪x i, R₀ (x i)⟫_ℂ = ∑' k : ℕ, wrScalarDiss R₀ P (x i) ω (k + 1) ∧
          RCLike.re ⟪x i, R₀ (x i)⟫_ℂ =
            ∑' k : ℕ, ∑' r : wrAtomIndex R₀ P (k + 1) ω,
              ‖⟪x i, wrAtom R₀ P (k + 1) ω r⟫_ℂ‖ ^ 2 ∧
          HasSum (fun p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω ↦
            ‖⟪x i, wrBranchAtom R₀ P ω p⟫_ℂ‖ ^ 2) (RCLike.re ⟪x i, R₀ (x i)⟫_ℂ) ∧
          ∀ p, wrBranchAtom R₀ P ω p ∈ wrInitialSupport R₀ :=
  fun i ↦ thm_6_2_atomic_expansion_of_exists_leakage hR₀ hP hTr hLeak (x i) hq_nonneg hq_sum

end Probabilistic

/-! ### 3. Intended-Domain Non-Vacuity Witness on `ℓ²(ℕ, ℂ)` -/

section Witness

private theorem geomHalfNNSeq_antitone : Antitone (fun n : ℕ ↦ (2⁻¹ : ℝ≥0) ^ n) :=
  fun _ _ h ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) h

/-- **Infinite-dimensional non-vacuity witness on `ℓ²(ℕ, ℂ)`**: for the injective geometric
diagonal trace-class operator `D` (`D eₙ = 2⁻ⁿ eₙ`), complementary projections `P 0, P 1`, and
`x = b 0 + (1 / 2 : ℂ) • b 1`, we have `0 < re ⟪x, D x⟫_ℂ = 9 / 8` and there exists a branch
`ω` in the `ν_x`-full-measure set `Ω_x` satisfying the unconditional atomic expansion
`HasSum (fun p ↦ ‖⟪x, wrBranchAtom D P ω p⟫_ℂ‖ ^ 2) (RCLike.re ⟪x, D x⟫_ℂ)` with all atoms in
`wrInitialSupport D`. -/
theorem exists_wrAtomicExpansion_lp_witness :
    ∃ (D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))
      (P : Fin 2 → (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)))
      (x : ℓ^2(ℕ, ℂ)) (q : Fin 2 → ℝ)
      (hP : ∀ j, IsStarProjection (P j))
      (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1),
      0 ≤ D ∧ IsTraceClassOp D ∧ D ≠ 0 ∧ wrInitialSupport D = ⊤ ∧
      P 0 ≠ 0 ∧ P 1 ≠ 0 ∧ HasLeakage D P 1 ∧
      x ≠ 0 ∧
      RCLike.re ⟪x, D x⟫_ℂ = 9 / 8 ∧
      0 < RCLike.re ⟪x, D x⟫_ℂ ∧
      ∃ Ω_x : Set (ℕ → Fin 2),
        MeasurableSet Ω_x ∧
        wrEnergyMeasure D P x q hP hq_nonneg hq_sum Ω_x = 1 ∧
        ∃ ω ∈ Ω_x,
          Countable (Σ k : ℕ, wrAtomIndex D P (k + 1) ω) ∧
          HasSum (fun k ↦ wrScalarDiss D P x ω (k + 1)) (RCLike.re ⟪x, D x⟫_ℂ) ∧
          RCLike.re ⟪x, D x⟫_ℂ = ∑' k : ℕ, wrScalarDiss D P x ω (k + 1) ∧
          RCLike.re ⟪x, D x⟫_ℂ =
            ∑' k : ℕ, ∑' r : wrAtomIndex D P (k + 1) ω,
              ‖⟪x, wrAtom D P (k + 1) ω r⟫_ℂ‖ ^ 2 ∧
          HasSum (fun p : Σ k : ℕ, wrAtomIndex D P (k + 1) ω ↦
            ‖⟪x, wrBranchAtom D P ω p⟫_ℂ‖ ^ 2) (RCLike.re ⟪x, D x⟫_ℂ) ∧
          ∀ p, wrBranchAtom D P ω p ∈ wrInitialSupport D := by
  let d : ℓ^∞(ℕ, ℂ) := lp.ofAntitone ℂ geomHalfNNSeq_antitone
  let D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  let b : HilbertBasis ℕ ℂ ℓ^2(ℕ, ℂ) := default
  have hb_eq (n : ℕ) : b n = lp.single 2 n (1 : ℂ) := by
    dsimp only [b]
    rw [← HilbertBasis.repr_self b n]
    rfl
  have hd_eq (n : ℕ) : d n = (((2⁻¹ : ℝ) ^ n : ℝ) : ℂ) := by simp [d]
  have hD_isPos : D.IsPositive := lp.isPositive_diagonalCLM_ofAntitone geomHalfNNSeq_antitone
  have hD_pos : 0 ≤ D := ContinuousLinearMap.nonneg_iff_isPositive.mpr hD_isPos
  have hD_tc : IsTraceClassOp D := by
    rw [isTraceClassOp_iff, ← hD_isPos.summable_re_inner_iff_mem_traceClass b]
    have hdiag (n : ℕ) : RCLike.re ⟪b n, D (b n)⟫_ℂ = (2⁻¹ : ℝ) ^ n := by
      rw [hb_eq n]
      simp only [D, lp.diagonalCLM_single, mul_one, lp.inner_single_left, lp.single_apply,
        Pi.single_eq_same, hd_eq n]
      rw [RCLike.inner_apply, map_one, mul_one]
      exact Complex.ofReal_re _
    simp_rw [hdiag]
    exact summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hD_ne : D ≠ 0 := by
    intro h0
    have hval := congr($h0 (b 0))
    rw [hb_eq 0, zero_apply] at hval
    simp only [D, lp.diagonalCLM_single, mul_one, hd_eq 0] at hval
    have hcoord := congrArg (fun f : ℓ^2(ℕ, ℂ) ↦ (f : ℕ → ℂ) 0) hval
    simp at hcoord
  have hD_ker : D.ker = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    rw [Submodule.mem_bot]
    ext n
    have hvn := congrArg (fun f : ℓ^2(ℕ, ℂ) ↦ (f : ℕ → ℂ) n) hv
    simp only [D, lp.diagonalCLM_apply, lp.coeFn_zero, Pi.zero_apply, hd_eq n] at hvn
    have hdn_ne : (((2⁻¹ : ℝ) ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact (mul_eq_zero.mp hvn).resolve_left hdn_ne
  have hsupp : wrInitialSupport D = ⊤ := by
    rw [wrInitialSupport_eq_ker_orthogonal hD_pos, hD_ker, Submodule.bot_orthogonal_eq_top]
  let U : Submodule ℂ ℓ^2(ℕ, ℂ) := Submodule.span ℂ {b 0}
  let P : Fin 2 → (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) :=
    Fin.cons U.starProjection (Fin.cons Uᗮ.starProjection finZeroElim)
  have hP : ∀ j, IsStarProjection (P j) := fun j ↦ by
    fin_cases j <;> simp [P]
  have hb0_mem : b 0 ∈ U := Submodule.subset_span (Set.mem_singleton (b 0))
  have hb1_orth : b 1 ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact b.orthonormal.2 (by decide)
  have hP0_ne : P 0 ≠ 0 := by
    intro h0
    have hval := congr($h0 (b 0))
    have hp0 : P 0 (b 0) = b 0 := U.starProjection_eq_self_iff.mpr hb0_mem
    rw [hp0, zero_apply] at hval
    have hn := b.orthonormal.1 0
    rw [hval, norm_zero] at hn
    norm_num at hn
  have hP1_ne : P 1 ≠ 0 := by
    intro h1
    have hval := congr($h1 (b 1))
    have hp1 : P 1 (b 1) = b 1 := Uᗮ.starProjection_eq_self_iff.mpr hb1_orth
    rw [hp1, zero_apply] at hval
    have hn := b.orthonormal.1 1
    rw [hval, norm_zero] at hn
    norm_num at hn
  have hsum_proj : P 0 + P 1 = 1 := by
    ext v
    simp [P]
  have hleak : HasLeakage D P 1 := by
    rw [hasLeakage_iff]
    refine ⟨one_pos, fun v _ ↦ ?_⟩
    rw [Fin.sum_univ_two, one_mul, ← map_add, ← inner_add_right, ← add_apply,
      hsum_proj, one_apply_eq_self, inner_self_eq_norm_sq]
  let x : ℓ^2(ℕ, ℂ) := b 0 + (1 / 2 : ℂ) • b 1
  have h00 : ⟪b 0, b 0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 0]
    norm_num
  have h11 : ⟪b 1, b 1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 1]
    norm_num
  have h01 : ⟪b 0, b 1⟫_ℂ = 0 := b.orthonormal.2 (by decide)
  have h10 : ⟪b 1, b 0⟫_ℂ = 0 := b.orthonormal.2 (by decide)
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hinner : ⟪b 0, x⟫_ℂ = 0 := by rw [hx0, inner_zero_right]
    simp only [x, inner_add_right, inner_smul_right, h00, h01, mul_zero, add_zero] at hinner
    exact one_ne_zero hinner
  have hD_b0 : D (b 0) = b 0 := by
    rw [hb_eq 0]
    simp only [D, lp.diagonalCLM_single, hd_eq 0, pow_zero, Complex.ofReal_one, mul_one]
  have hD_b1 : D (b 1) = (1 / 2 : ℂ) • b 1 := by
    rw [hb_eq 1]
    simp only [D, lp.diagonalCLM_single, hd_eq 1, pow_one, mul_one, ← lp.single_smul,
      smul_eq_mul]
    norm_num
  have hDx : D x = b 0 + (1 / 4 : ℂ) • b 1 := by
    rw [show x = b 0 + (1 / 2 : ℂ) • b 1 from rfl, map_add, map_smul, hD_b0, hD_b1, smul_smul]
    norm_num
  have hx_inner : RCLike.re ⟪x, D x⟫_ℂ = 9 / 8 := by
    rw [show x = b 0 + (1 / 2 : ℂ) • b 1 from rfl, hDx]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      h00, h01, h10, h11]
    norm_num
  have hx_pos : 0 < RCLike.re ⟪x, D x⟫_ℂ := by
    rw [hx_inner]
    norm_num
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hq_nonneg : ∀ j, 0 ≤ q j := fun _ ↦ by norm_num [q]
  have hq_sum : ∑ j, q j = 1 := by norm_num [q, Fin.sum_univ_two]
  obtain ⟨Ω_x, hΩx_meas, hΩx_prob, hΩx_prop⟩ :=
    thm_6_2_atomic_expansion hD_pos hP hD_tc hleak x hq_nonneg hq_sum
  have hne_empty : Ω_x.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hΩx_prob
    exact zero_ne_one hΩx_prob
  obtain ⟨ω, hω⟩ := hne_empty
  exact ⟨D, P, x, q, hP, hq_nonneg, hq_sum, hD_pos, hD_tc, hD_ne, hsupp, hP0_ne, hP1_ne, hleak,
    hx_ne, hx_inner, hx_pos, Ω_x, hΩx_meas, hΩx_prob, ω, hω, hΩx_prop ω hω⟩

end Witness

end Papers.arxiv_2601_00349
