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

public import Papers.arxiv_2606_12593.GeneralHilbert
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Compactness.Compact

/-!
# Finite-Dimensional Characterizations and Perturbation Bounds for g-Norm Retrieval

Converse orthogonality criterion, three-way quantitative characterization, and perturbation
bounds for generalized norm retrieval on `EuclideanSpace ℝ (Fin n)` with real-valued
measurement functionals `Λ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ`.

## Main declarations

- `injective_of_surjective_adjoint`: surjectivity of `U.adjoint` implies injectivity of `U`
  (Remark 2.1).
- `isGNormRetrieval_of_orthogonal_span_adjoint_real`,
  `isGNormRetrieval_of_orthogonal_span_adjoint_euclidean`: converse orthogonality criterion
  for real-valued families `Λ : ι → H →L[ℝ] ℝ` (repaired Theorem 2.5).
- `retrievalResidual`: the quadratic retrieval functional `R_{h,ε}(x, y)`.
- `isGNormRetrieval_tfae_real`: three-way equivalence between g-norm retrieval, non-orthogonal
  adjoint witnesses, and uniform coercivity of `retrievalResidual` (repaired Theorem 2.6).
- `stability_retrievalResidual_real`: quantitative perturbation stability of the coercivity
  bound `R'_{h,ε}(x, y) ≥ (C₀ / 2) * ‖x‖ ^ 2 * ‖y‖ ^ 2` for each fixed `ε ≠ 0` and `h ≠ 0`.
- `stability_isGNormRetrieval_real_of_le_one`: full open-neighborhood perturbation stability of
  g-norm retrieval for `n ≤ 1` (covering every case over `ℬ(ℝ^n, ℝ)` where `Λ_i^*` is
  surjective).

## Source correspondence

From `g-retrieval-new.tex` (`arXiv:2606.12593`):

- Section 2, Theorem 2.5 (lines 239–245):
  `isGNormRetrieval_of_orthogonal_span_adjoint_real` and
  `isGNormRetrieval_of_orthogonal_span_adjoint_euclidean` (repaired with codomain `ℝ` matching
  the proof's Riesz representation).
- Section 2, Remark 2.1 (lines 246–248): `injective_of_surjective_adjoint`.
- Section 2, Theorem 2.6 (lines 249–272): `retrievalResidual` and
  `isGNormRetrieval_tfae_real` (repaired with codomain `ℝ` and `[Fintype ι]`).
- Section 2, Theorem 2.7 (lines 274–332): `stability_retrievalResidual_real` (the fixed-`ε`
  coercivity perturbation bound established in lines 279–330) and
  `stability_isGNormRetrieval_real_of_le_one` (full g-norm retrieval stability for `n ≤ 1`).

## Formalization notes

1. In `g-retrieval-new.tex` lines 239–332, Theorems 2.5, 2.6, and 2.7 were stated with codomain
   `ℂ` (`ℬ(ℝ^n, ℂ)`) rather than `ℝ` (`ℬ(ℝ^n, ℝ)`), even though the proof of Theorem 2.5
   applies Riesz representation in `ℝ^n` and deduces `⟨x, z_i⟩ = ±⟨y, z_i⟩` from
   `|⟨x, z_i⟩| = |⟨y, z_i⟩|`. Over `ℂ`, all three fail on `ℝ^2`.
2. In Theorem 2.7 (lines 274–332), the proof chooses the perturbation radius `λ` depending on
   `C₀(ε)` (line 290) and then invokes `(3) ⇒ (1)` of Theorem 2.6 (which requires a single `Θ`
   to satisfy coercivity uniformly for all `ε ≠ 0`). For `n ≥ 2`, full g-norm retrieval fails
   under arbitrarily small perturbations even over `ℬ(ℝ^2, ℝ)` (e.g.,
   `Λ₁(x₁, x₂) = x₁, Λ₂(x₁, x₂) = x₂` perturbed by `Θ₂(x₁, x₂) = (λ/2) x₁ + x₂`), whereas
   fixed-`ε` coercivity stability (`stability_retrievalResidual_real`) and full g-norm retrieval
   stability for `n ≤ 1` (`stability_isGNormRetrieval_real_of_le_one`) hold unconditionally.
   All counterexamples are formalized in `Papers/arxiv_2606_12593/Examples.lean`.
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2606_12593

section ConverseAndRemark

/-- If the Hilbert adjoint `U.adjoint : K →L[𝕜] H` is surjective, then
`U : H →L[𝕜] K` is injective. -/
theorem injective_of_surjective_adjoint
    {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    {U : H →L[𝕜] K} (hU : Function.Surjective U.adjoint) :
    Function.Injective U := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← inner_self_eq_zero (𝕜 := 𝕜)]
  obtain ⟨y, rfl⟩ := hU x
  rw [ContinuousLinearMap.adjoint_inner_left, hx, inner_zero_right]

/-- Converse orthogonality theorem on real Hilbert spaces: if
`Λ : ι → H →L[ℝ] ℝ` satisfies `(span ⋃ i ∈ I₁, range Λ_i*)ᗮ ⟂ (span ⋃ i ∈ I₂, range Λ_i*)ᗮ`
for every partition `I₁ ∪ I₂ = univ`, then `Λ` performs g-norm retrieval. -/
theorem isGNormRetrieval_of_orthogonal_span_adjoint_real
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Λ : ι → H →L[ℝ] ℝ}
    (hortho : ∀ I₁ I₂ : Set ι, I₁ ∪ I₂ = Set.univ →
      (Submodule.span ℝ (⋃ i ∈ I₁, Set.range (Λ i).adjoint))ᗮ ⟂
        (Submodule.span ℝ (⋃ i ∈ I₂, Set.range (Λ i).adjoint))ᗮ) :
    IsGNormRetrieval Λ := by
  rw [isGNormRetrieval_iff]
  intro x y hxy
  let I₁ : Set ι := {i : ι | Λ i x = -Λ i y}
  let I₂ : Set ι := Set.univ \ I₁
  have hcov : I₁ ∪ I₂ = Set.univ := Set.union_sdiff_self.trans (Set.union_univ I₁)
  have hxplus : x + y ∈ (Submodule.span ℝ (⋃ i ∈ I₁, Set.range (Λ i).adjoint))ᗮ := by
    refine (mem_orthogonal_span_iUnion_range_adjoint_iff Λ I₁ (x + y)).mpr fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, I₁] at hi
    rw [map_add, hi, neg_add_cancel]
  have hxminus : x - y ∈ (Submodule.span ℝ (⋃ i ∈ I₂, Set.range (Λ i).adjoint))ᗮ := by
    refine (mem_orthogonal_span_iUnion_range_adjoint_iff Λ I₂ (x - y)).mpr fun i hi ↦ ?_
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, I₁, I₂] at hi
    have habs : |Λ i x| = |Λ i y| := by simpa [Real.norm_eq_abs] using hxy i
    rcases abs_eq_abs.mp habs with heq | hneg
    · rw [map_sub, heq, sub_self]
    · exact absurd hneg hi
  have hperp := hortho I₁ I₂ hcov
  rw [Submodule.isOrtho_iff_inner_eq] at hperp
  have hinner : ⟪x + y, x - y⟫_ℝ = 0 := hperp (x + y) hxplus (x - y) hxminus
  have hdiff : ‖x‖ ^ 2 - ‖y‖ ^ 2 = 0 := by
    have hexp : ⟪x + y, x - y⟫_ℝ = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm y x,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    linarith
  have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := sub_eq_zero.mp hdiff
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- Specialization of `isGNormRetrieval_of_orthogonal_span_adjoint_real` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem isGNormRetrieval_of_orthogonal_span_adjoint_euclidean {n : ℕ} {ι : Type*}
    {Λ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hortho : ∀ I₁ I₂ : Set ι, I₁ ∪ I₂ = Set.univ →
      (Submodule.span ℝ (⋃ i ∈ I₁, Set.range (Λ i).adjoint))ᗮ ⟂
        (Submodule.span ℝ (⋃ i ∈ I₂, Set.range (Λ i).adjoint))ᗮ) :
    IsGNormRetrieval Λ :=
  isGNormRetrieval_of_orthogonal_span_adjoint_real hortho

end ConverseAndRemark

section QuantitativeAndStability

/-- The quadratic retrieval residual
`R_{h,ε}(x, y) = |⟪x, y⟫ - ε * ‖x‖ * ‖y‖|² + ‖h‖⁻⁴ * ∑ i, |⟪Λ_i^* h, x⟫|² * |⟪Λ_i^* h, y⟫|²`
for a finite family `Λ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ`. -/
noncomputable def retrievalResidual {n : ℕ} {ι : Type*} [Fintype ι]
    (Λ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (h ε : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |⟪x, y⟫_ℝ - ε * ‖x‖ * ‖y‖| ^ 2 +
    (1 / ‖h‖ ^ 4) * ∑ i : ι, |⟪(Λ i).adjoint h, x⟫_ℝ| ^ 2 * |⟪(Λ i).adjoint h, y⟫_ℝ| ^ 2

private lemma retrievalResidual_nonneg {n : ℕ} {ι : Type*} [Fintype ι]
    (Λ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (h ε : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ retrievalResidual Λ h ε x y := by
  unfold retrievalResidual
  positivity

private lemma retrievalResidual_smul {n : ℕ} {ι : Type*} [Fintype ι]
    (Λ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (h ε : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    retrievalResidual Λ h ε x y =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 * retrievalResidual Λ h ε (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hnu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le), inv_mul_cancel₀ hnx]
  have hnv : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hny_pos.le), inv_mul_cancel₀ hny]
  unfold retrievalResidual
  rw [hnu, hnv, mul_one, mul_one, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real, inner_smul_right, abs_mul,
    abs_of_pos (inv_pos.mpr hnx_pos), abs_of_pos (inv_pos.mpr hny_pos)]
  have hterm₁ :
      |⟪x, y⟫_ℝ - ε * ‖x‖ * ‖y‖| ^ 2 =
        ‖x‖ ^ 2 * ‖y‖ ^ 2 * |‖x‖⁻¹ * (‖y‖⁻¹ * ⟪x, y⟫_ℝ) - ε| ^ 2 := by
    have hlin : ⟪x, y⟫_ℝ - ε * ‖x‖ * ‖y‖ =
        ‖x‖ * ‖y‖ * (‖x‖⁻¹ * (‖y‖⁻¹ * ⟪x, y⟫_ℝ) - ε) := by
      field_simp [hnx, hny]
    rw [hlin, abs_mul, abs_mul, abs_of_pos hnx_pos, abs_of_pos hny_pos]
    ring
  have hterm₂ :
      (∑ i : ι, |⟪(Λ i).adjoint h, x⟫_ℝ| ^ 2 * |⟪(Λ i).adjoint h, y⟫_ℝ| ^ 2) =
        ‖x‖ ^ 2 * ‖y‖ ^ 2 *
          ∑ i : ι, (‖x‖⁻¹ * |⟪(Λ i).adjoint h, x⟫_ℝ|) ^ 2 *
            (‖y‖⁻¹ * |⟪(Λ i).adjoint h, y⟫_ℝ|) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hnx, hny]
  rw [hterm₁, hterm₂]
  ring

private lemma isGNormRetrieval_of_retrievalResidual_coercive {n : ℕ} {ι : Type*} [Fintype ι]
    (Λ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hcoerc : ∀ ε : ℝ, ε ≠ 0 → ∀ h : ℝ, h ≠ 0 → ∃ C₀ > 0,
      ∀ x y : EuclideanSpace ℝ (Fin n),
        C₀ * ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ retrievalResidual Λ h ε x y) :
    IsGNormRetrieval Λ := by
  refine isGNormRetrieval_of_orthogonal_span_adjoint_euclidean fun I₁ I₂ hcov ↦ ?_
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  by_contra hxy
  have hx_ne : x ≠ 0 := by rintro rfl; simp at hxy
  have hy_ne : y ≠ 0 := by rintro rfl; simp at hxy
  have hx0 : ∀ i ∈ I₁, Λ i x = 0 :=
    (mem_orthogonal_span_iUnion_range_adjoint_iff Λ I₁ x).mp hx
  have hy0 : ∀ i ∈ I₂, Λ i y = 0 :=
    (mem_orthogonal_span_iUnion_range_adjoint_iff Λ I₂ y).mp hy
  let ε : ℝ := ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)
  have hε : ε ≠ 0 :=
    div_ne_zero hxy (mul_ne_zero (norm_ne_zero_iff.mpr hx_ne) (norm_ne_zero_iff.mpr hy_ne))
  obtain ⟨C₀, hC₀, hbound⟩ := hcoerc ε hε 1 one_ne_zero
  have hres0 : retrievalResidual Λ 1 ε x y = 0 := by
    unfold retrievalResidual
    have hfirst : ⟪x, y⟫_ℝ - ε * ‖x‖ * ‖y‖ = 0 := by
      dsimp [ε]
      field_simp [norm_ne_zero_iff.mpr hx_ne, norm_ne_zero_iff.mpr hy_ne]
      ring
    have hsum0 :
        ∑ i : ι, |⟪(Λ i).adjoint 1, x⟫_ℝ| ^ 2 * |⟪(Λ i).adjoint 1, y⟫_ℝ| ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : i ∈ I₁ ∪ I₂ := by rw [hcov]; exact Set.mem_univ i
      rcases hi with hi₁ | hi₂
      · have hix : ⟪(Λ i).adjoint 1, x⟫_ℝ = 0 := by
          rw [ContinuousLinearMap.adjoint_inner_left, hx0 i hi₁, inner_zero_right]
        simp [hix]
      · have hiy : ⟪(Λ i).adjoint 1, y⟫_ℝ = 0 := by
          rw [ContinuousLinearMap.adjoint_inner_left, hy0 i hi₂, inner_zero_right]
        simp [hiy]
    simp only [hfirst, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      norm_one, one_pow, div_one, one_mul, hsum0, add_zero]
  have hpos : 0 < C₀ * ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
    mul_pos (mul_pos hC₀ (sq_pos_of_pos (norm_pos_iff.mpr hx_ne)))
      (sq_pos_of_pos (norm_pos_iff.mpr hy_ne))
  linarith [hbound x y]

/-- Three-way characterization of generalized norm retrieval on `EuclideanSpace ℝ (Fin n)`
for a finite real-valued family `Λ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ`:
1. `Λ` performs g-norm retrieval;
2. for every non-orthogonal `x, y`, there exist `i : ι` and `h : ℝ` with
   `⟪Λ_i^* h, x⟫ * ⟪Λ_i^* h, y⟫ ≠ 0`;
3. for every `ε ≠ 0` and `h ≠ 0`, there exists `C₀ > 0` such that
   `R_{h,ε}(x, y) ≥ C₀ * ‖x‖ ^ 2 * ‖y‖ ^ 2` for all `x, y`. -/
theorem isGNormRetrieval_tfae_real {n : ℕ} {ι : Type*} [Fintype ι]
    (Λ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    List.TFAE [
      IsGNormRetrieval Λ,
      ∀ x y : EuclideanSpace ℝ (Fin n), ⟪x, y⟫_ℝ ≠ 0 →
        ∃ (i : ι) (h : ℝ), ⟪(Λ i).adjoint h, x⟫_ℝ * ⟪(Λ i).adjoint h, y⟫_ℝ ≠ 0,
      ∀ ε : ℝ, ε ≠ 0 → ∀ h : ℝ, h ≠ 0 → ∃ C₀ > 0,
        ∀ x y : EuclideanSpace ℝ (Fin n),
          C₀ * ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ retrievalResidual Λ h ε x y
    ] := by
  tfae_have 1 → 2 := fun hΛ _ _ hxy ↦ exists_inner_adjoint_mul_ne_zero_euclidean hΛ hxy
  tfae_have 2 → 3 := by
    intro hall ε hε h hh
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, zero_lt_one, fun x y ↦ ?_⟩
      have hx : x = 0 := Subsingleton.elim x 0
      simp [hx, retrievalResidual_nonneg]
    · have : NeZero n := ⟨hn⟩
      let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
      have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
      have hSS_compact : IsCompact (S ×ˢ S) := (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)
      let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
        fun p ↦ retrievalResidual Λ h ε p.1 p.2
      have hF_cont : Continuous F := by
        unfold F retrievalResidual
        fun_prop
      obtain ⟨p₀, hp₀, hp₀_min⟩ :=
        hSS_compact.exists_isMinOn (hS_ne.prod hS_ne) hF_cont.continuousOn
      have hp₀₁ : ‖p₀.1‖ = 1 := by simpa [S] using hp₀.1
      have hp₀₂ : ‖p₀.2‖ = 1 := by simpa [S] using hp₀.2
      have hC₀_nonneg : 0 ≤ F p₀ := retrievalResidual_nonneg Λ h ε p₀.1 p₀.2
      have hC₀_ne : F p₀ ≠ 0 := by
        intro hzero
        have hsum_nonneg :
            0 ≤ (1 / ‖h‖ ^ 4) *
              ∑ i : ι, |⟪(Λ i).adjoint h, p₀.1⟫_ℝ| ^ 2 * |⟪(Λ i).adjoint h, p₀.2⟫_ℝ| ^ 2 := by
          positivity
        have hfirst_zero : |⟪p₀.1, p₀.2⟫_ℝ - ε * ‖p₀.1‖ * ‖p₀.2‖| ^ 2 = 0 := by
          unfold F retrievalResidual at hzero
          linarith [sq_nonneg |⟪p₀.1, p₀.2⟫_ℝ - ε * ‖p₀.1‖ * ‖p₀.2‖|]
        have hsecond_zero :
            (1 / ‖h‖ ^ 4) *
              ∑ i : ι, |⟪(Λ i).adjoint h, p₀.1⟫_ℝ| ^ 2 * |⟪(Λ i).adjoint h, p₀.2⟫_ℝ| ^ 2 = 0 := by
          unfold F retrievalResidual at hzero
          linarith [sq_nonneg |⟪p₀.1, p₀.2⟫_ℝ - ε * ‖p₀.1‖ * ‖p₀.2‖|]
        have hinner_eq : ⟪p₀.1, p₀.2⟫_ℝ = ε := by
          have habs0 := abs_eq_zero.mp (sq_eq_zero_iff.mp hfirst_zero)
          rw [hp₀₁, hp₀₂, mul_one, mul_one] at habs0
          exact sub_eq_zero.mp habs0
        have hinner_ne : ⟪p₀.1, p₀.2⟫_ℝ ≠ 0 := hinner_eq ▸ hε
        obtain ⟨i, h', hprod'⟩ := hall p₀.1 p₀.2 hinner_ne
        have hh_pos : 0 < 1 / ‖h‖ ^ 4 := by positivity
        have hsum0 :
            ∑ j : ι, |⟪(Λ j).adjoint h, p₀.1⟫_ℝ| ^ 2 * |⟪(Λ j).adjoint h, p₀.2⟫_ℝ| ^ 2 = 0 :=
          (mul_eq_zero.mp hsecond_zero).resolve_left hh_pos.ne'
        have hterm0 :
            |⟪(Λ i).adjoint h, p₀.1⟫_ℝ| ^ 2 * |⟪(Λ i).adjoint h, p₀.2⟫_ℝ| ^ 2 = 0 :=
          Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by positivity) |>.mp hsum0 i
            (Finset.mem_univ i)
        have hprod0 : ⟪(Λ i).adjoint h, p₀.1⟫_ℝ * ⟪(Λ i).adjoint h, p₀.2⟫_ℝ = 0 := by
          rcases mul_eq_zero.mp hterm0 with h1 | h2
          · exact mul_eq_zero_of_left (abs_eq_zero.mp (sq_eq_zero_iff.mp h1)) _
          · exact mul_eq_zero_of_right _ (abs_eq_zero.mp (sq_eq_zero_iff.mp h2))
        have hh'_ne : h' ≠ 0 := by
          rintro rfl
          simp at hprod'
        have hadj_scale : (Λ i).adjoint h' = (h' / h) • (Λ i).adjoint h := by
          have h1 : (Λ i).adjoint h' = h' • (Λ i).adjoint 1 := by
            simpa using map_smul ((Λ i).adjoint) h' (1 : ℝ)
          have h2 : (Λ i).adjoint h = h • (Λ i).adjoint 1 := by
            simpa using map_smul ((Λ i).adjoint) h (1 : ℝ)
          rw [h1, h2, smul_smul, div_mul_cancel₀ _ hh]
        rw [hadj_scale, inner_smul_left, inner_smul_left] at hprod'
        simp only [RCLike.conj_to_real] at hprod'
        have hfac :
            (h' / h * ⟪(Λ i).adjoint h, p₀.1⟫_ℝ) * (h' / h * ⟪(Λ i).adjoint h, p₀.2⟫_ℝ) = 0 := by
          calc (h' / h * ⟪(Λ i).adjoint h, p₀.1⟫_ℝ) * (h' / h * ⟪(Λ i).adjoint h, p₀.2⟫_ℝ)
              = (h' / h) ^ 2 * (⟪(Λ i).adjoint h, p₀.1⟫_ℝ * ⟪(Λ i).adjoint h, p₀.2⟫_ℝ) := by ring
            _ = 0 := by rw [hprod0, mul_zero]
        exact hprod' hfac
      refine ⟨F p₀, lt_of_le_of_ne hC₀_nonneg hC₀_ne.symm, fun x y ↦ ?_⟩
      by_cases hx : x = 0
      · simp [hx, retrievalResidual_nonneg]
      by_cases hy : y = 0
      · simp [hy, retrievalResidual_nonneg]
      have hu : ‖x‖⁻¹ • x ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
      have hv : ‖y‖⁻¹ • y ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)
      have hmin := hp₀_min (Set.mk_mem_prod hu hv)
      rw [retrievalResidual_smul Λ h ε hx hy]
      calc F p₀ * ‖x‖ ^ 2 * ‖y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 * F p₀ := by ring
        _ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 * F (‖x‖⁻¹ • x, ‖y‖⁻¹ • y) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
  tfae_have 3 → 1 := isGNormRetrieval_of_retrievalResidual_coercive Λ
  tfae_finish

private lemma adjoint_inner_le_sqrt_mul {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {C : ℝ} (hΨ : ‖Ψ‖ ≤ Real.sqrt C)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |⟪Ψ.adjoint h, x⟫_ℝ| ≤ Real.sqrt C * ‖h‖ * ‖x‖ := by
  have hadj_norm : ‖Ψ.adjoint‖ = ‖Ψ‖ := by simp
  calc |⟪Ψ.adjoint h, x⟫_ℝ| ≤ ‖Ψ.adjoint h‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖Ψ.adjoint‖ * ‖h‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (Ψ.adjoint.le_opNorm h) (norm_nonneg x)
    _ = ‖Ψ‖ * ‖h‖ * ‖x‖ := by rw [hadj_norm]
    _ ≤ Real.sqrt C * ‖h‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΨ (norm_nonneg h)) (norm_nonneg x)

private lemma residual_diff_bound {n : ℕ} {ι : Type*} [Fintype ι]
    {Λ Θ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {B B' lam : ℝ}
    (hB : IsGBesselWithBound Λ B) (hB' : IsGBesselWithBound Θ B')
    (hlam_nonneg : 0 ≤ lam) (hlam : ∀ i : ι, ‖Λ i - Θ i‖ ≤ lam)
    {h : ℝ} (hh : h ≠ 0) (ε : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    retrievalResidual Λ h ε x y - retrievalResidual Θ h ε x y ≤
      lam * (Real.sqrt B + Real.sqrt B') * (B + B') * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hh_ne : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  unfold retrievalResidual
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  have hstep1 :
      ∑ i : ι, (|⟪(Λ i).adjoint h, x⟫_ℝ| ^ 2 * |⟪(Λ i).adjoint h, y⟫_ℝ| ^ 2 -
          |⟪(Θ i).adjoint h, x⟫_ℝ| ^ 2 * |⟪(Θ i).adjoint h, y⟫_ℝ| ^ 2) ≤
        lam * (Real.sqrt B + Real.sqrt B') * ‖h‖ ^ 2 * ‖x‖ * ‖y‖ *
          ∑ i : ι, (|⟪(Λ i).adjoint h, x⟫_ℝ| * |⟪(Λ i).adjoint h, y⟫_ℝ| +
            |⟪(Θ i).adjoint h, x⟫_ℝ| * |⟪(Θ i).adjoint h, y⟫_ℝ|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set a₁ := |⟪(Λ i).adjoint h, x⟫_ℝ|
    set b₁ := |⟪(Λ i).adjoint h, y⟫_ℝ|
    set a₂ := |⟪(Θ i).adjoint h, x⟫_ℝ|
    set b₂ := |⟪(Θ i).adjoint h, y⟫_ℝ|
    have hfactor :
        a₁ ^ 2 * b₁ ^ 2 - a₂ ^ 2 * b₂ ^ 2 = (a₁ * b₁ - a₂ * b₂) * (a₁ * b₁ + a₂ * b₂) := by
      ring
    rw [hfactor]
    have habs_diff : a₁ * b₁ - a₂ * b₂ ≤
        |⟪(Λ i).adjoint h, x⟫_ℝ * ⟪(Λ i).adjoint h, y⟫_ℝ -
          ⟪(Θ i).adjoint h, x⟫_ℝ * ⟪(Θ i).adjoint h, y⟫_ℝ| := by
      calc a₁ * b₁ - a₂ * b₂ ≤ |a₁ * b₁ - a₂ * b₂| := le_abs_self _
        _ = abs (|⟪(Λ i).adjoint h, x⟫_ℝ * ⟪(Λ i).adjoint h, y⟫_ℝ| -
              |⟪(Θ i).adjoint h, x⟫_ℝ * ⟪(Θ i).adjoint h, y⟫_ℝ|) := by
            simp only [a₁, b₁, a₂, b₂, abs_mul]
        _ ≤ |⟪(Λ i).adjoint h, x⟫_ℝ * ⟪(Λ i).adjoint h, y⟫_ℝ -
              ⟪(Θ i).adjoint h, x⟫_ℝ * ⟪(Θ i).adjoint h, y⟫_ℝ| := abs_abs_sub_abs_le _ _
    have htele :
        |⟪(Λ i).adjoint h, x⟫_ℝ * ⟪(Λ i).adjoint h, y⟫_ℝ -
          ⟪(Θ i).adjoint h, x⟫_ℝ * ⟪(Θ i).adjoint h, y⟫_ℝ| ≤
          lam * (Real.sqrt B + Real.sqrt B') * ‖h‖ ^ 2 * ‖x‖ * ‖y‖ := by
      have hid :
          ⟪(Λ i).adjoint h, x⟫_ℝ * ⟪(Λ i).adjoint h, y⟫_ℝ -
            ⟪(Θ i).adjoint h, x⟫_ℝ * ⟪(Θ i).adjoint h, y⟫_ℝ =
          ⟪(Λ i).adjoint h, x⟫_ℝ * ⟪(Λ i - Θ i).adjoint h, y⟫_ℝ +
            ⟪(Λ i - Θ i).adjoint h, x⟫_ℝ * ⟪(Θ i).adjoint h, y⟫_ℝ := by
        rw [map_sub, sub_apply, inner_sub_left, inner_sub_left]
        ring
      rw [hid]
      have h1 := adjoint_inner_le_sqrt_mul (hB.opNorm_le i) h x
      have h2 := adjoint_inner_le_sqrt_mul (hB'.opNorm_le i) h y
      have h3x : |⟪(Λ i - Θ i).adjoint h, x⟫_ℝ| ≤ lam * ‖h‖ * ‖x‖ := by
        have hsq : ‖Λ i - Θ i‖ ≤ Real.sqrt (lam ^ 2) := by
          rw [Real.sqrt_sq hlam_nonneg]
          exact hlam i
        simpa [Real.sqrt_sq hlam_nonneg] using adjoint_inner_le_sqrt_mul hsq h x
      have h3y : |⟪(Λ i - Θ i).adjoint h, y⟫_ℝ| ≤ lam * ‖h‖ * ‖y‖ := by
        have hsq : ‖Λ i - Θ i‖ ≤ Real.sqrt (lam ^ 2) := by
          rw [Real.sqrt_sq hlam_nonneg]
          exact hlam i
        simpa [Real.sqrt_sq hlam_nonneg] using adjoint_inner_le_sqrt_mul hsq h y
      calc |⟪(Λ i).adjoint h, x⟫_ℝ * ⟪(Λ i - Θ i).adjoint h, y⟫_ℝ +
              ⟪(Λ i - Θ i).adjoint h, x⟫_ℝ * ⟪(Θ i).adjoint h, y⟫_ℝ|
          ≤ |⟪(Λ i).adjoint h, x⟫_ℝ| * |⟪(Λ i - Θ i).adjoint h, y⟫_ℝ| +
              |⟪(Λ i - Θ i).adjoint h, x⟫_ℝ| * |⟪(Θ i).adjoint h, y⟫_ℝ| := by
            simpa only [abs_mul] using
              abs_add_le (⟪(Λ i).adjoint h, x⟫_ℝ * ⟪(Λ i - Θ i).adjoint h, y⟫_ℝ)
                (⟪(Λ i - Θ i).adjoint h, x⟫_ℝ * ⟪(Θ i).adjoint h, y⟫_ℝ)
        _ ≤ (Real.sqrt B * ‖h‖ * ‖x‖) * (lam * ‖h‖ * ‖y‖) +
              (lam * ‖h‖ * ‖x‖) * (Real.sqrt B' * ‖h‖ * ‖y‖) :=
            add_le_add (mul_le_mul h1 h3y (abs_nonneg _) (by positivity))
              (mul_le_mul h3x h2 (abs_nonneg _) (by positivity))
        _ = lam * (Real.sqrt B + Real.sqrt B') * ‖h‖ ^ 2 * ‖x‖ * ‖y‖ := by ring
    exact mul_le_mul_of_nonneg_right (habs_diff.trans htele) (by positivity)
  have hsum_prod :
      ∑ i : ι, (|⟪(Λ i).adjoint h, x⟫_ℝ| * |⟪(Λ i).adjoint h, y⟫_ℝ| +
          |⟪(Θ i).adjoint h, x⟫_ℝ| * |⟪(Θ i).adjoint h, y⟫_ℝ|) ≤
        (B + B') * ‖h‖ ^ 2 * ‖x‖ * ‖y‖ := by
    rw [Finset.sum_add_distrib]
    have hcs_fun : ∀ (Ψ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {C : ℝ},
        IsGBesselWithBound Ψ C →
        ∑ i : ι, |⟪(Ψ i).adjoint h, x⟫_ℝ| * |⟪(Ψ i).adjoint h, y⟫_ℝ| ≤
          C * ‖h‖ ^ 2 * ‖x‖ * ‖y‖ := by
      intro Ψ C hΨ
      have hterm_eq : ∀ z : EuclideanSpace ℝ (Fin n),
          ∑ i : ι, |⟪(Ψ i).adjoint h, z⟫_ℝ| ^ 2 = ‖h‖ ^ 2 * ∑ i : ι, ‖Ψ i z‖ ^ 2 := by
        intro z
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp only [RCLike.inner_apply, conj_trivial, abs_mul, Real.norm_eq_abs]
        ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun i ↦ |⟪(Ψ i).adjoint h, x⟫_ℝ|) (fun i ↦ |⟪(Ψ i).adjoint h, y⟫_ℝ|)
      rw [hterm_eq x, hterm_eq y] at hcs
      have htx : (∑ i : ι, ‖Ψ i x‖ ^ 2) ≤ C * ‖x‖ ^ 2 := by
        simpa [tsum_fintype] using hΨ.tsum_le x
      have hty : (∑ i : ι, ‖Ψ i y‖ ^ 2) ≤ C * ‖y‖ ^ 2 := by
        simpa [tsum_fintype] using hΨ.tsum_le y
      have hsq_le :
          (∑ i : ι, |⟪(Ψ i).adjoint h, x⟫_ℝ| * |⟪(Ψ i).adjoint h, y⟫_ℝ|) ^ 2 ≤
            (C * ‖h‖ ^ 2 * ‖x‖ * ‖y‖) ^ 2 := by
        calc (∑ i : ι, |⟪(Ψ i).adjoint h, x⟫_ℝ| * |⟪(Ψ i).adjoint h, y⟫_ℝ|) ^ 2
            ≤ (‖h‖ ^ 2 * ∑ i : ι, ‖Ψ i x‖ ^ 2) * (‖h‖ ^ 2 * ∑ i : ι, ‖Ψ i y‖ ^ 2) := hcs
          _ ≤ (‖h‖ ^ 2 * (C * ‖x‖ ^ 2)) * (‖h‖ ^ 2 * (C * ‖y‖ ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left htx (sq_nonneg ‖h‖))
                (mul_le_mul_of_nonneg_left hty (sq_nonneg ‖h‖))
                (mul_nonneg (sq_nonneg ‖h‖) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
                (mul_nonneg (sq_nonneg ‖h‖) (mul_nonneg hΨ.nonneg (sq_nonneg ‖x‖)))
          _ = (C * ‖h‖ ^ 2 * ‖x‖ * ‖y‖) ^ 2 := by ring
      nlinarith [Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦
        mul_nonneg (abs_nonneg ⟪(Ψ i).adjoint h, x⟫_ℝ) (abs_nonneg ⟪(Ψ i).adjoint h, y⟫_ℝ),
        mul_nonneg (mul_nonneg (mul_nonneg hΨ.nonneg (sq_nonneg ‖h‖)) (norm_nonneg x))
          (norm_nonneg y)]
    linarith [hcs_fun Λ hB, hcs_fun Θ hB']
  have hprod_bound :
      ∑ i : ι, (|⟪(Λ i).adjoint h, x⟫_ℝ| ^ 2 * |⟪(Λ i).adjoint h, y⟫_ℝ| ^ 2 -
          |⟪(Θ i).adjoint h, x⟫_ℝ| ^ 2 * |⟪(Θ i).adjoint h, y⟫_ℝ| ^ 2) ≤
        ‖h‖ ^ 4 * (lam * (Real.sqrt B + Real.sqrt B') * (B + B') * ‖x‖ ^ 2 * ‖y‖ ^ 2) := by
    calc ∑ i : ι, (|⟪(Λ i).adjoint h, x⟫_ℝ| ^ 2 * |⟪(Λ i).adjoint h, y⟫_ℝ| ^ 2 -
            |⟪(Θ i).adjoint h, x⟫_ℝ| ^ 2 * |⟪(Θ i).adjoint h, y⟫_ℝ| ^ 2)
        ≤ lam * (Real.sqrt B + Real.sqrt B') * ‖h‖ ^ 2 * ‖x‖ * ‖y‖ *
            ∑ i : ι, (|⟪(Λ i).adjoint h, x⟫_ℝ| * |⟪(Λ i).adjoint h, y⟫_ℝ| +
              |⟪(Θ i).adjoint h, x⟫_ℝ| * |⟪(Θ i).adjoint h, y⟫_ℝ|) := hstep1
      _ ≤ lam * (Real.sqrt B + Real.sqrt B') * ‖h‖ ^ 2 * ‖x‖ * ‖y‖ *
            ((B + B') * ‖h‖ ^ 2 * ‖x‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left hsum_prod (by positivity)
      _ = ‖h‖ ^ 4 * (lam * (Real.sqrt B + Real.sqrt B') * (B + B') * ‖x‖ ^ 2 * ‖y‖ ^ 2) := by
          ring
  calc (1 / ‖h‖ ^ 4) *
        ∑ i : ι, (|⟪(Λ i).adjoint h, x⟫_ℝ| ^ 2 * |⟪(Λ i).adjoint h, y⟫_ℝ| ^ 2 -
          |⟪(Θ i).adjoint h, x⟫_ℝ| ^ 2 * |⟪(Θ i).adjoint h, y⟫_ℝ| ^ 2)
      ≤ (1 / ‖h‖ ^ 4) *
          (‖h‖ ^ 4 * (lam * (Real.sqrt B + Real.sqrt B') * (B + B') * ‖x‖ ^ 2 * ‖y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod_bound (by positivity)
    _ = lam * (Real.sqrt B + Real.sqrt B') * (B + B') * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
        field_simp [hh_ne]

/-- Quantitative perturbation stability of `retrievalResidual`: if `Λ` is a g-norm retrieval
and g-Bessel family on `EuclideanSpace ℝ (Fin n)` with `[Fintype ι]`, then for every fixed
`ε ≠ 0` and `h ≠ 0` there exist `C₀ > 0` and `lam > 0` such that every `Θ` with
`∀ i, ‖Λ i - Θ i‖ < lam` is a g-Bessel family and satisfies
`R'_{h,ε}(x, y) ≥ (C₀ / 2) * ‖x‖ ^ 2 * ‖y‖ ^ 2` for all `x, y`. -/
theorem stability_retrievalResidual_real {n : ℕ} {ι : Type*} [Fintype ι]
    {Λ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hΛ : IsGNormRetrieval Λ) (hBess : IsGBessel Λ)
    {ε h : ℝ} (hε : ε ≠ 0) (hh : h ≠ 0) :
    ∃ C₀ > 0, ∃ lam > 0, ∀ Θ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      (∀ i : ι, ‖Λ i - Θ i‖ < lam) →
        IsGBessel Θ ∧
          ∀ x y : EuclideanSpace ℝ (Fin n),
            (C₀ / 2) * ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ retrievalResidual Θ h ε x y := by
  by_cases hempty : IsEmpty ι
  · by_cases hn : n = 0
    · subst hn
      refine ⟨1, zero_lt_one, 1, zero_lt_one, fun Θ _ ↦ ⟨?_, fun x y ↦ ?_⟩⟩
      · refine isGBessel_iff.mpr ⟨0, isGBesselWithBound_iff.mpr ⟨le_rfl, fun x ↦ ?_⟩⟩
        simp [Subsingleton.elim x 0]
      · simp [Subsingleton.elim x 0, retrievalResidual_nonneg]
    · exfalso
      have : NeZero n := ⟨hn⟩
      obtain ⟨x, hx⟩ :=
        (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).mpr zero_le_one
      have hx0 : x ≠ 0 := by
        simp only [Metric.mem_sphere, dist_zero_right] at hx
        exact norm_ne_zero_iff.mp (by linarith)
      have h0 : ‖x‖ = ‖(0 : EuclideanSpace ℝ (Fin n))‖ :=
        isGNormRetrieval_iff.mp hΛ x 0 fun i ↦ False.elim (hempty.false i)
      exact hx0 (norm_eq_zero.mp (by simpa using h0))
  · have : Nonempty ι := not_isEmpty_iff.mp hempty
    obtain ⟨B, hB⟩ := isGBessel_iff.mp hBess
    let N : ℝ := Fintype.card ι
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have h13 := (isGNormRetrieval_tfae_real Λ).out 1 3
    obtain ⟨C₀, hC₀, hR_lower⟩ := h13.mp hΛ ε hε h hh
    let B₁ : ℝ := (Real.sqrt B + Real.sqrt N) ^ 2
    have hB₁_pos : 0 < B₁ := by
      have : 0 < Real.sqrt B + Real.sqrt N :=
        add_pos_of_nonneg_of_pos (Real.sqrt_nonneg B) (Real.sqrt_pos.mpr hN_pos)
      exact sq_pos_of_pos this
    have hdenom_pos : 0 < 2 * (Real.sqrt B + Real.sqrt B₁) * (B + B₁) := by
      have h1 : 0 < Real.sqrt B + Real.sqrt B₁ :=
        add_pos_of_nonneg_of_pos (Real.sqrt_nonneg B) (Real.sqrt_pos.mpr hB₁_pos)
      have h2 : 0 < B + B₁ := add_pos_of_nonneg_of_pos hB.nonneg hB₁_pos
      positivity
    let lam : ℝ := min 1 (C₀ / (2 * (Real.sqrt B + Real.sqrt B₁) * (B + B₁)))
    have hlam_pos : 0 < lam := lt_min zero_lt_one (div_pos hC₀ hdenom_pos)
    have hlam_le_one : lam ≤ 1 := min_le_left _ _
    refine ⟨C₀, hC₀, lam, hlam_pos, fun Θ hΘ ↦ ?_⟩
    have hdiff : ∀ x : EuclideanSpace ℝ (Fin n),
        Summable (fun i ↦ ‖Λ i x - Θ i x‖ ^ 2) ∧
          (∑' i, ‖Λ i x - Θ i x‖ ^ 2) ≤ N * ‖x‖ ^ 2 := by
      intro x
      refine ⟨Summable.of_finite, ?_⟩
      rw [tsum_fintype]
      calc ∑ i : ι, ‖Λ i x - Θ i x‖ ^ 2
          ≤ ∑ _i : ι, ‖x‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle : ‖Λ i x - Θ i x‖ ≤ 1 * ‖x‖ := by
              calc ‖Λ i x - Θ i x‖ = ‖(Λ i - Θ i) x‖ := rfl
                _ ≤ ‖Λ i - Θ i‖ * ‖x‖ := (Λ i - Θ i).le_opNorm x
                _ ≤ lam * ‖x‖ := mul_le_mul_of_nonneg_right (hΘ i).le (norm_nonneg x)
                _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hlam_le_one (norm_nonneg x)
            nlinarith [norm_nonneg (Λ i x - Θ i x), norm_nonneg x]
        _ = N * ‖x‖ ^ 2 := by simp [N]
    have hB' : IsGBesselWithBound Θ B₁ := gBessel_perturbation hB hN_pos.le hdiff
    refine ⟨hB'.isGBessel, fun x y ↦ ?_⟩
    have hdiff_res := residual_diff_bound hB hB' hlam_pos.le (fun i ↦ (hΘ i).le) hh ε x y
    have hlam_mul : lam * (Real.sqrt B + Real.sqrt B₁) * (B + B₁) ≤ C₀ / 2 := by
      have hle_div : lam ≤ C₀ / (2 * (Real.sqrt B + Real.sqrt B₁) * (B + B₁)) := min_le_right _ _
      have h1 : lam * (2 * (Real.sqrt B + Real.sqrt B₁) * (B + B₁)) ≤ C₀ :=
        (le_div_iff₀ hdenom_pos).mp hle_div
      linarith
    have hprod_nonneg : 0 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by positivity
    have hscaled :
        lam * (Real.sqrt B + Real.sqrt B₁) * (B + B₁) * ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤
          (C₀ / 2) * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      calc lam * (Real.sqrt B + Real.sqrt B₁) * (B + B₁) * ‖x‖ ^ 2 * ‖y‖ ^ 2
          = (lam * (Real.sqrt B + Real.sqrt B₁) * (B + B₁)) * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by ring
        _ ≤ (C₀ / 2) * (‖x‖ ^ 2 * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_right hlam_mul hprod_nonneg
        _ = (C₀ / 2) * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
    linarith [hR_lower x y]

/-- Full open-neighborhood perturbation stability of g-norm retrieval on `EuclideanSpace ℝ (Fin n)`
for `n ≤ 1` (the exact dimension range where `Λ_i^* : ℝ → ℝ^n` can be surjective). -/
theorem stability_isGNormRetrieval_real_of_le_one {n : ℕ} (hn : n ≤ 1) {ι : Type*} [Finite ι]
    {Λ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hΛ : IsGNormRetrieval Λ) (hBess : IsGBessel Λ) :
    ∃ lam > 0, ∀ Θ : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      (∀ i : ι, ‖Λ i - Θ i‖ < lam) → IsGNormRetrieval Θ ∧ IsGBessel Θ := by
  cases nonempty_fintype ι
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, zero_lt_one, fun Θ _ ↦ ⟨?_, ?_⟩⟩
    · rw [isGNormRetrieval_iff]
      intro x y _
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    · refine isGBessel_iff.mpr ⟨0, isGBesselWithBound_iff.mpr ⟨le_rfl, fun x ↦ ?_⟩⟩
      simp [Subsingleton.elim x 0]
  · have hn1 : n = 1 := by omega
    subst hn1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      simp [h0] at he₀_norm
    have hex : ∃ i₀ : ι, Λ i₀ ≠ 0 := by
      by_contra! hall0
      have h0 : ‖e₀‖ = ‖(0 : EuclideanSpace ℝ (Fin 1))‖ :=
        isGNormRetrieval_iff.mp hΛ e₀ 0 fun i ↦ by simp [hall0 i]
      exact he₀_ne (norm_eq_zero.mp (by simpa using h0))
    obtain ⟨i₀, hi₀⟩ := hex
    obtain ⟨B, hB⟩ := isGBessel_iff.mp hBess
    let N : ℝ := Fintype.card ι
    let lam : ℝ := ‖Λ i₀‖
    have hlam_pos : 0 < lam := norm_pos_iff.mpr hi₀
    refine ⟨lam, hlam_pos, fun Θ hΘ ↦ ⟨?_, ?_⟩⟩
    · have hΘi₀ : Θ i₀ ≠ 0 := by
        intro h0
        have hlt := hΘ i₀
        rw [h0, sub_zero] at hlt
        exact lt_irrefl _ hlt
      rw [isGNormRetrieval_iff]
      intro x y hxy
      have hspan : ∀ z : EuclideanSpace ℝ (Fin 1), z = (z 0) • e₀ := by
        intro z
        ext j
        fin_cases j
        simp [e₀]
      have hΘ_ne0 : Θ i₀ e₀ ≠ 0 := by
        intro h0
        apply hΘi₀
        ext z
        rw [hspan z, map_smul, h0, smul_zero, zero_apply]
      have hmul : |x 0| * |Θ i₀ e₀| = |y 0| * |Θ i₀ e₀| := by
        have h1 : Θ i₀ x = x 0 * Θ i₀ e₀ := by
          conv_lhs => rw [hspan x]
          simp [smul_eq_mul]
        have h2 : Θ i₀ y = y 0 * Θ i₀ e₀ := by
          conv_lhs => rw [hspan y]
          simp [smul_eq_mul]
        have hxy₀ : ‖Θ i₀ x‖ = ‖Θ i₀ y‖ := hxy i₀
        rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul] at hxy₀
        exact hxy₀
      have habs : |x 0| = |y 0| := mul_right_cancel₀ (abs_ne_zero.mpr hΘ_ne0) hmul
      rw [hspan x, hspan y, norm_smul, norm_smul, he₀_norm, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, habs]
    · have hdiff : ∀ x : EuclideanSpace ℝ (Fin 1),
          Summable (fun i ↦ ‖Λ i x - Θ i x‖ ^ 2) ∧
            (∑' i, ‖Λ i x - Θ i x‖ ^ 2) ≤ (N * lam ^ 2) * ‖x‖ ^ 2 := by
        intro x
        refine ⟨Summable.of_finite, ?_⟩
        rw [tsum_fintype]
        calc ∑ i : ι, ‖Λ i x - Θ i x‖ ^ 2
            ≤ ∑ _i : ι, (lam * ‖x‖) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hle : ‖Λ i x - Θ i x‖ ≤ lam * ‖x‖ := by
                calc ‖Λ i x - Θ i x‖ = ‖(Λ i - Θ i) x‖ := rfl
                  _ ≤ ‖Λ i - Θ i‖ * ‖x‖ := (Λ i - Θ i).le_opNorm x
                  _ ≤ lam * ‖x‖ := mul_le_mul_of_nonneg_right (hΘ i).le (norm_nonneg x)
              nlinarith [norm_nonneg (Λ i x - Θ i x), mul_nonneg hlam_pos.le (norm_nonneg x)]
          _ = (N * lam ^ 2) * ‖x‖ ^ 2 := by simp [N]; ring
      exact (gBessel_perturbation hB (by positivity) hdiff).isGBessel

end QuantitativeAndStability

end Papers.arxiv_2606_12593
